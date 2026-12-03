#!/usr/bin/env python3
"""Independent Python check of the twelve (n,4) difference triangle sets before the Lean build.
Usage: python3 verify_dts.py <deposit folder>"""
import sys, os, hashlib
D = sys.argv[1]
EXPECT = {  # file: (n, scope, unused value or None, sum of lengths)
 "dts_16_4_scope160_perfect.txt": (16,160,None,2337),
 "dts_17_4_scope171.txt": (17,171,166,2639),
 "dts_18_4_scope180_perfect.txt": (18,180,None,2958),
 "dts_19_4_scope191.txt": (19,191,176,3290),
 "dts_20_4_scope200_perfect.txt": (20,200,None,3646),
 "dts_21_4_scope211.txt": (21,211,190,4022),
 "dts_22_4_scope220_perfect.txt": (22,220,None,4403),
 "dts_24_4_scope240_perfect.txt": (24,240,None,5239),
 "dts_16_4_scope160_perfect_sumlen2333.txt": (16,160,None,2333),
 "dts_18_4_scope180_perfect_sumlen2948.txt": (18,180,None,2948),
 "dts_18_4_scope180_perfect_sumlen2950.txt": (18,180,None,2950),
 "dts_20_4_scope200_perfect_sumlen3637.txt": (20,200,None,3637),
}
ok = True
for f,(n,sc,unused,sl) in EXPECT.items():
    p = os.path.join(D,f)
    rows = [list(map(int,l.split())) for l in open(p) if l.strip() and not l.startswith('#')]
    diffs = [r[j]-r[i] for r in rows for i in range(5) for j in range(i+1,5)]
    checks = [len(rows)==n, all(len(r)==5 and r[0]==0 and all(r[i]<r[i+1] for i in range(4)) for r in rows),
              len(set(diffs))==10*n, max(r[-1] for r in rows)==sc, sum(r[-1] for r in rows)==sl]
    target = set(range(1,10*n+1)) if unused is None else set(range(1,sc+1))-{unused}
    checks.append(set(diffs)==target)
    good = all(checks); ok &= good
    print(("OK  " if good else "FAIL"), f, n, sc, unused, sl, checks, hashlib.sha256(open(p,'rb').read()).hexdigest())
print("ALL OK" if ok else "DISAGREEMENT"); sys.exit(0 if ok else 1)
