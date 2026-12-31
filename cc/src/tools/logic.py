#!/usr/bin/env python3
"""The shortest code for every function of three bits: and, or, xor, and-not (BMI1) and not, up to four steps.

A word of 64 bits is 64 of these at once, so the compiler (cc/src/ir/combine.cpp) finds code such as `(x & ~y) | (~x & y)`
here: it works out what its 8 combinations of bits give, and reads the best steps from the table. Of the 256 functions, 244
have code of at most four steps; the other 12 need five, and the table says 0. All programs are tried, half a second.

  cc/src/tools/logic.py          writes cc/src/ir/logic.inc
  cc/src/tools/logic.py check    fails if the table is not what the search finds"""
import sys
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / 'ir/logic.inc'
AND, OR, XOR, NOT_AND, AND_NOT, NOT = range(6)
INPUTS = (0xaa, 0xcc, 0xf0)
STEPS = 4


def after(op, a, b):
    return (a & b, a | b, a ^ b, ~a & b, a & ~b, ~a)[op] & 255


def search():
    """The best steps of each function: fewest, then the shortest chain, then the fewest and-nots"""
    best = {f: (0, ()) for f in (0, 255, *INPUTS)}
    # What can be reached with the values so far. The same set of values is only looked at once
    level = {frozenset(INPUTS): (INPUTS, (0, 0, 0), (), 0)}
    for step in range(1, STEPS + 1):
        found = {}
        for known, (values, depth, steps, and_nots) in level.items():
            for j in range(len(values)):
                for i in range(j + 1):
                    for op in (NOT,) if i == j else (AND, OR, XOR, NOT_AND, AND_NOT):
                        v = after(op, values[i], values[j])
                        if v in known or v in (0, 255):
                            continue
                        d = 1 + max(depth[i], depth[j])
                        n = and_nots + (op in (NOT_AND, AND_NOT))
                        code = steps + ((op, i, j),)
                        cost = step * 100 + d * 10 + n
                        if v not in best or cost < best[v][0]:
                            best[v] = cost, code
                        if step < STEPS:
                            found.setdefault(known | {v}, (values + (v,), depth + (d,), code, n))
        level = found
    return {f: steps for f, (_, steps) in best.items()}


def table():
    best = search()
    words = []
    for f in range(256):
        word = 0
        for k, (op, i, j) in enumerate(best.get(f, ())):
            word |= (op << 6 | i << 3 | j) << 9 * k
        words.append(word)
    lines = ['// Made by cc/src/tools/logic.py: the steps for each function of three bits, 9 bits a step: operation, and the numbers of two values.',
             '// 0: the function is one of its inputs or a constant, or needs more than four steps']
    for at in range(0, 256, 12):
        lines.append(' '.join(f'{w:#x},' for w in words[at:at + 12]))
    return '\n'.join(lines) + '\n'


def main():
    text = table()
    if sys.argv[1:] == ['check']:
        ok = OUT.read_text() == text
        print('the table is up to date' if ok else f'{OUT} is not what the search finds')
        sys.exit(not ok)
    OUT.write_text(text)


if __name__ == '__main__':
    main()
