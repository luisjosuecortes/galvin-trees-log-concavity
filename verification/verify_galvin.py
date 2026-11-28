"""Exact, independent checks for the Galvin tree family. Python standard library only."""
from __future__ import annotations
import argparse
import hashlib
import json
import math
import platform
import time
from pathlib import Path


def add(a, b):
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def power(a, n):
    out = [1]
    while n:
        if n % 2:
            out = mul(out, a)
        n //= 2
        if n:
            a = mul(a, a)
    return out


def galvin_graph(m, t):
    """Return the literal adjacency list, rooted at vertex zero."""
    g = [[]]
    def attach(parent):
        child = len(g)
        g.append([parent])
        g[parent].append(child)
        return child
    for _ in range(m):
        w = attach(0)
        for _ in range(t):
            x = attach(w)
            attach(x)
    if len(g) != 1 + m + 2 * m * t:
        raise AssertionError('wrong vertex count')
    if sum(map(len, g)) != 2 * (len(g) - 1):
        raise AssertionError('wrong edge count')
    return g


def tree_polynomial(g):
    """Count by actual tree edges, with separate excluded/included root states."""
    seen = set()
    def visit(v, parent):
        if v in seen:
            raise AssertionError('input is not a tree')
        seen.add(v)
        excluded, included = [1], [0, 1]
        for w in g[v]:
            if w != parent:
                a, b = visit(w, v)
                excluded = mul(excluded, add(a, b))
                included = mul(included, a)
        return excluded, included
    a, b = visit(0, -1)
    if len(seen) != len(g):
        raise AssertionError('input is disconnected')
    p = add(a, b)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def formula(m, t):
    branch = add(power([1, 2], t), [0] + power([1, 1], t))
    return add(power(branch, m), [0] + power([1, 2], m * t))


def weighted_deficit(a, b, q):
    return sum(math.comb(a, ell) * math.comb(b, q - ell) * 2 ** (a - ell)
               for ell in range(q + 1) if ell <= a and q - ell <= b)


def f2(m, t):
    return sum(math.comb(m, q + 2) * weighted_deficit((m - q - 2) * t,
               (q + 2) * t, q) for q in range(m - 1))


def run(max_t):
    start = time.perf_counter()
    cases = []
    for t in range(max_t + 1):
        p = tree_polynomial(galvin_graph(t, t))
        explicit = formula(t, t)
        while len(explicit) > 1 and explicit[-1] == 0:
            explicit.pop()
        if p != explicit:
            raise AssertionError(('tree/formula disagreement', t))
        failures = [k for k in range(1, len(p) - 1) if p[k] ** 2 < p[k-1] * p[k+1]]
        case = {'t': t, 'vertices': 1+t+2*t*t, 'degree': len(p)-1,
                'all_failure_indices': failures, 'tree_equals_formula': True}
        if t >= 2:
            k = t*t+2
            a,b,c = [p[j] if j < len(p) else 0 for j in (k-1,k,k+1)]
            if b != f2(t,t):
                raise AssertionError(('f2 disagreement',t))
            case.update({'index':k,'triple':list(map(str,[a,b,c])),
                         'gap':str(a*c-b*b),'strict_failure':a*c>b*b,
                         'sufficient_condition':4*t**3 <= 2**t})
            if (t >= 4) != (a*c > b*b):
                raise AssertionError(('unexpected diagonal behavior',t))
        if t <= 3:
            case['coefficients'] = p
            if failures:
                raise AssertionError(('unexpected small-case failure',t))
        cases.append(case)
    altered = formula(4,4)
    altered[18] += altered[18]
    if altered == tree_polynomial(galvin_graph(4,4)):
        raise AssertionError('negative control did not distinguish corrupted coefficient')
    return {'status':'EXACT_FINITE_CHECK_ONLY','domain':{'m_equals_t':True,'t_min':0,'t_max':max_t},
            'method':'literal-tree dynamic programming versus independent polynomial formula and weighted-deficit sum',
            'python':platform.python_version(),'seconds':time.perf_counter()-start,
            'negative_control_detected':True,'cases':cases}


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--max-t',type=int,default=13)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    if not 4 <= args.max_t <= 20:
        ap.error('--max-t must be between 4 and 20')
    result=run(args.max_t)
    result['script_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    with args.output.open('x') as f:
        json.dump(result,f,indent=2)
        f.write('\n')
    print(json.dumps({'output':str(args.output),'cases':len(result['cases']),
                      'seconds':result['seconds'],'all_checks_passed':True}))
