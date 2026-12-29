"""Small deterministic checks on strings, not on the proof's prefix-profile type."""
from collections import Counter
from fractions import Fraction
from itertools import product


def check(condition):
    if not condition:
        raise ValueError("finite identity failed")


def periodic(w, d):
    return w[d:] == w[:-d]


def abelian(w):
    h, r = divmod(len(w), 2)
    return h > 0 and not r and w[:h].count("1") == w[h:].count("1")


def pieces(w):
    return {w[i:j] for i in range(len(w)) for j in range(i + 1, len(w) + 1)}


def exhaustive():
    shifts = equal = tests = 0
    for m in range(1, 7):
        for letters in product("01", repeat=2*m+1):
            w = "".join(letters)
            for p in range(1, m+1):
                if periodic(w[:-1], p):
                    for d in range(1, m+1):
                        if periodic(w[1:], d):
                            check(periodic(w[1:], p))
                            shifts += 1
                            equal += int(p+d == 2*m)
    for n in range(1, 11):
        for letters in product("01", repeat=n):
            w = "".join(letters)
            total = len(pieces(w))
            for d in range(1, n+1):
                values = {w[j:j+d].count("1") for j in range(n-d+1)}
                check((len(values) == 1) == periodic(w, d))
                check(total <= n*d or len(values) > 1)
                tests += 1
    print("Adjacent periods / boundary / substring tests:", shifts, equal, tests)


def mechanical(p, q, n, r=0):
    return "".join(str(((i+1)*p+r)//q - (i*p+r)//q) for i in range(n))


def witness():
    p, q = 1, 2
    totals = []
    for r in range(3):
        n = (r+2)*q
        w = mechanical(p, q, n)
        scale = n+1
        a, b = p*scale+1, q*scale
        check(mechanical(a, b, n) == w)
        check(w == w[:q]*(r+2))
        total = 0
        for size in range(1, n+1):
            factors = {w[i:i+size] for i in range(n-size+1)}
            values = {v.count("1") for v in factors}
            check(max(values)-min(values) <= 1 and len(factors) <= q)
            total += len(factors)
        check(total <= n*q)
        totals.append(total)
        p, q = a, b
    print("Distinct substrings at horizons 4, 30, 1240:", totals)


def grids():
    count = 0
    for p, q in [(1597, 4181), (985, 2378), (610, 1597)]:
        w = mechanical(p, q, q)
        k = next(i for i in range(2, 20) if 2 <= w[:2*i].count("1") <= 2*i-2)
        width = 2*k+2
        cuts = {i for i in range(0, q, 2) if w[:i].count("1") % 2 == 0}
        for t in (1, 2, 3):
            m = width*t
            n = 5*m + t-1
            x = next(i for i in range(2*m, q-n)
                     if not any(periodic(w[i:i+2*m], d) for d in range(1, m+1)))
            def marks(start):
                return [min(cuts.intersection(range(i, i+width)))
                        for i in range(start, start+m, width)]
            inner = {w[i:j] for i in marks(x-m) for j in marks(x+2*m)}
            outer = {w[i:i+n] for i in range(x-2*m, x-m)}
            check(len(inner) == t*t and len(outer) == m)
            check(all(abelian(v) and all(v in u for u in outer) for v in inner))
            count += 1
    print("Common-family grids:", count)


def distributions():
    tests = 0
    for p, den, n in [(13, 34, 17), (29, 70, 19), (101, 3031, 24)]:
        hist = Counter(mechanical(p, den, n, r) for r in range(den))
        total = {w: len(pieces(w)) for w in hist}
        squares = {w: sum(map(abelian, pieces(w))) for w in hist}
        u = Fraction(sum(squares.values()), len(hist))
        weighted = Fraction(sum(hist[w]*squares[w] for w in hist), den)
        mean = Fraction(sum(hist[w]*total[w] for w in hist), den)
        check(min(squares.values()) <= weighted <= mean)
        check(min(squares.values()) <= u <= max(squares.values()))
        for d in range(1, n+1):
            b = (2*d*p + den)//(2*den)
            delta = abs(d*p - b*den)
            rare = sum(hist[w] for w in hist if w[:d].count("1") != b)
            nonperiod = sum(hist[w] for w in hist if not periodic(w, d))
            tail = sum(hist[w] for w in hist if total[w] > n*d)
            check(rare == delta and tail <= nonperiod <= (n-d+1)*delta)
            check(mean <= n*d + Fraction(n*(n+1)*(n-d+1)*delta, 2*den))
            tests += 1
        print("Rational phase test (p,den,n), equal / weighted:", (p, den, n), u, weighted)
    print("Tail and expectation bounds:", tests)


if __name__ == "__main__":
    exhaustive()
    witness()
    grids()
    distributions()
