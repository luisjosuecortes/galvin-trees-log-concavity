#!/usr/bin/env python3
"""Rebuild every project module and record the kernel-facing axiom audit.

Only this project's build directory is cleaned. Pinned dependency artifacts
remain available; the dependency manifest and all local Lean sources are hashed.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('--lake', default='lake')
parser.add_argument('--output', default='verification/lean-replay')
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
project = root / 'lean'
out = root / args.output
out.mkdir(parents=True, exist_ok=False)
lake = shutil.which(args.lake)
if lake is None:
    raise SystemExit('Lake was not found; install the pinned Lean toolchain first.')
env = os.environ.copy()
env['PATH'] = str(Path(lake).parent) + os.pathsep + env.get('PATH', '')
env['LEAN_NUM_THREADS'] = '2'
metadata = {
    'status': 'RUNNING',
    'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'working_directory': str(project),
    'scope': 'Clean build of all local modules; pinned dependency cache retained',
    'lean_num_threads': 2,
    'commands': [],
    'source_sha256': {},
}
sources = sorted(project.glob('*.lean')) + sorted((project/'ResearchLab').glob('*.lean'))
for path in sources + [project/'lean-toolchain', project/'lakefile.toml', project/'lake-manifest.json']:
    metadata['source_sha256'][str(path.relative_to(root))] = hashlib.sha256(path.read_bytes()).hexdigest()
for path in sources:
    if re.search(r'\b(sorry|sorryAx|native_decide|unsafe)\b|^\s*(?:(?:private|protected)\s+)?axiom\s',
                 path.read_text(), flags=re.MULTILINE):
        raise SystemExit(f'Forbidden proof token in {path}')
started = time.monotonic()
before = resource.getrusage(resource.RUSAGE_CHILDREN)
commands = [
    ('lean-version', [str(Path(lake).parent/'lean'), '--version']),
    ('lake-version', [lake, '--version']),
    ('clean', [lake, 'clean', 'research_lab']),
    ('build', [lake, 'build']),
    ('axioms', [lake, 'env', 'lean', 'Audit.lean']),
]
try:
    for label, command in commands:
        if label == 'build':
            if list((project/'.lake/build').rglob('*.olean')):
                raise RuntimeError('Local olean files remain after the clean step.')
            metadata['clean_local_olean_count'] = 0
        t0 = time.monotonic()
        result = subprocess.run(command, cwd=project, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                timeout=180, check=False)
        (out/f'{label}.log').write_text(result.stdout)
        metadata['commands'].append({'label': label, 'argv': command,
            'exit_code': result.returncode, 'elapsed_seconds': time.monotonic()-t0})
        print(f'{label}: exit {result.returncode}', flush=True)
        if result.returncode:
            raise RuntimeError(f'{label} failed; inspect its log.')
        if label == 'axioms':
            records = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", result.stdout)
            allowed = {'propext', 'Classical.choice', 'Quot.sound'}
            metadata['axioms'] = {name: [a.strip() for a in axioms.split(',') if a.strip()]
                                  for name, axioms in records}
            for name, axioms in metadata['axioms'].items():
                if not set(axioms) <= allowed:
                    raise RuntimeError(f'Unexpected axiom in {name}: {axioms}')
            for name in ['ResearchLab.tree_effective_failure', 'ResearchLab.tree_diagonal_failure']:
                if name not in metadata['axioms']:
                    raise RuntimeError(f'Missing main theorem audit: {name}')
    metadata['status'] = 'PASS'
except BaseException:
    metadata['status'] = 'FAIL'
    raise
finally:
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    metadata['elapsed_seconds'] = time.monotonic()-started
    metadata['child_cpu_seconds'] = (after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime)
    metadata['max_child_rss_kib'] = after.ru_maxrss
    (out/'manifest.json').write_text(json.dumps(metadata, indent=2)+'\n')
print(json.dumps({'status': metadata['status'], 'elapsed_seconds': metadata['elapsed_seconds'],
                  'child_cpu_seconds': metadata['child_cpu_seconds'], 'output': str(out)}, indent=2))
