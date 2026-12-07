# Skolem sequences of quadruplets: which orders exist

Notes from 2026-12-07 on problem `mo-99012` (MathOverflow 99012). They go with the section
"Beyond the statement" of `Proofs/Mo99012.lean`. Nothing here is part of a Left to Solve
submission. Like the rest of this repository, the programs and these notes were written by an AI
agent; the programs are not checked by Lean.

A Skolem sequence of quadruplets of order `n` is a sequence of length `4n` in which every
`k` in `1..n` occurs four times, at positions `p, p+k, p+2k, p+3k`.

**Prior work (found after the searches below were run).** These results are known. OEIS
[A284757](https://oeis.org/A284757), "Number of solutions to Nickerson variant of quadruples
version of Langford (or Langford-Skolem) problem" (F. A. C. Cariboni, 2017), gives, up to
reversal, 0 sequences for 2 ≤ n ≤ 23, 10 for n = 24, 55 for n = 25 and 0 for 26 ≤ n ≤ 31, with
all 65 sequences listed, and the formula "a(n) = 0 if (n mod 8) not in {0, 1}" (M. Alekseyev,
2023). The searches below agree with that entry. The order-24 sequence below is the reversal of
the first sequence listed there; the order-25 sequence in `Proofs/Mo99012.lean` is the 53rd.
All 65 listed sequences were checked here with a short script and are valid and distinct up to
reversal. The entry has no term for n = 32 or 33, the next orders the congruence allows.

## Summary

| Claim | How it is supported |
|---|---|
| An order `n` is possible only if `n ≡ 0` or `1 (mod 8)` | Lean theorem `order_mod_eight` |
| A sequence of order 24 exists | Lean theorem `exists_order_24` (explicit sequence, checked by `decide`) |
| No sequence of order 8, 9, 16 or 17 exists | Exhaustive computer search, three independent programs, not checked by Lean |
| So the smallest order above 1 is 24 (not 25) | The three lines above together; the same follows from OEIS A284757 |

The Lean theorem `order_small_cases` states exactly what is left to the search: an order
`n ≥ 2` is 8, 9, 16, 17, or at least 24.

## The sequence of order 24

```
23 24 2 4 2 21 2 4 2 5 17 4 8 22 5 4 18 14 15 5 8 11 20 23
5 24 21 17 8 12 10 14 11 15 18 22 8 19 13 16 10 12 20 11
17 14 23 21 15 24 10 13 18 12 11 16 19 22 9 14 10 17 20 15
13 12 6 9 21 23 18 16 6 24 7 19 9 13 6 22 3 7 20 3
6 9 3 16 7 3 1 1 1 1 19 7
```

The four 1s are inside the sequence (positions 90 to 93, counting from 0). A sequence made
from a Langford sequence of quadruplets by adding 1 to every entry has its four 1s at one
end, so this one is not of that kind.

## The congruence, in words

Give every position a weight of +1 or -1 and add the weights of all `4n` positions in two
ways, position by position and number by number.

1. Weight `(-1)^i`. The total is 0. An odd `k` adds 0, an even `k` adds four times the
   weight of its first position. So the first positions of the even numbers have weights
   that add up to 0. These are `floor(n/2)` values of +1 or -1, so `floor(n/2)` is even.
2. Weight +1 on positions `0, 1 (mod 4)` and -1 on positions `2, 3 (mod 4)`. The total is
   0. A `k` not divisible by 4 adds 0, a `k` divisible by 4 adds four times the weight of
   its first position. So `floor(n/4)` is even.

Both together give `n ≡ 0` or `1 (mod 8)`.

## The searches

`skolem_search.c` is an exact cover search (dancing links, smallest-column rule). The
largest number is limited to the first half of its possible start positions, which removes
mirror images.

Test of the program against known counts of Langford sequences (counted up to reversal):
L(2,7) = 26, L(2,8) = 150, L(3,9) = 3, L(3,10) = 5, L(3,17) = 13440. The program gives
these values. Where the range of start positions has a middle element, the sequences with
the largest number in the middle are counted twice by the program, so the raw output for
L(2,8), L(3,9) and L(3,17) is 172, 4 and 14432; the per-start lines give the corrected
totals.

Skolem quadruplets, full search, no sequence found:

| n | search nodes | time |
|---|---|---|
| 2 to 15 | at most 52,577 each | under 1 s |
| 16 | 173,214 | 0.3 s |
| 17 | 588,981 | 0.7 s |
| 18 | 2,177,954 | 2.3 s |
| 19 | 7,889,505 | 8.0 s |
| 20 | 29,283,066 | 30.9 s |

Order 24: with the number 24 starting at position 0 there is no sequence (665,515,322
nodes, 675 s). With 24 starting at position 1 the sequence above was found, and the run was
stopped. The number of sequences of order 24 was not determined.

`second_check.c` is a second, simpler program (fill the lowest free position; bit masks).
It also finds no sequence for n = 8, 9, 16, 17. `sat_check.py`, a SAT encoding (CaDiCaL through
python-sat) finds none for n = 2 to 17 (n = 17 took 820 s).

The runs above were made on a Linux machine. `skolem_search.c` was built and run again on a
Windows PC (gcc) for n = 8, 9, 16 and 17: no sequence, with the same node counts (44, 123,
173,214 and 588,981). The order-24 sequence was also checked by a separate short Python test.

How to run:

```
gcc -O2 -o skolem_search skolem_search.c
./skolem_search 4 0 17 0 0        # S=4 copies, offset 0 (Skolem), n=17, count all, no extra pruning
./skolem_search 4 0 24 1 0 1 1    # n=24, stop at first sequence, largest number at start 1
gcc -O2 -o second_check second_check.c
./second_check B 17
```

## Limits

* The exclusion of 8, 9, 16 and 17 rests on the search programs, not on Lean. A simple
  search written inside Lean and run by the kernel needed about 40 s for n = 12 (about
  14,000 nodes); n = 16 and 17 need millions of nodes, so this route was not pursued. A
  linear-programming certificate does not exist either (the fractional relaxation is
  feasible for 8, 9, 16 and 17).
* Literature. See "Prior work" at the top: the counts and the congruence for this variant are
  in OEIS A284757. For Langford sequences of quadruplets, J. E. Miller's page "Langford's
  Problem" gives the congruence `n ≡ -1` or `0 (mod 8)` (attributed there to Levine, with a
  remark that the attribution is uncertain) and L(4,24) = 3; his table of solutions has no
  column for the variant treated here. The MathOverflow question had no answer and no comment
  on 2026-12-07.
* Orders above 25 that satisfy the congruence (32, 33, ...) were not searched here, apart from
  two short runs for 32 and 33 that found nothing and did not finish. The number of sequences
  of order 24 was not determined here; the OEIS entry gives 10.
