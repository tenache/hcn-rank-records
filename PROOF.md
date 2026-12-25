# Highly composite rank records: the proof

**Theorem.** A number is both highly composite and a rank record exactly when it is one of
**1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720**.

Lean: `HcnRankRecords.hcn_rankRecord_iff` in `Solution.lean` (axioms `propext`, `Classical.choice`,
`Quot.sound`). Each step below names the Lean result that proves it.

## Definitions
- `d(n)`: the number of divisors. `n` is **highly composite** if `d(m) < d(n)` for every `m < n`.
- `H(n)`: the number of ordered factorizations of `n` into factors `> 1` (OEIS A074206), so
  `H(1) = 1` and `H(n) = Σ H(d)` over the divisors `d < n` of `n`. `n` is a **rank record** if
  `H(m) < H(n)` for every `0 < m < n`.
- `v_p(n)`: the exponent of the prime `p` in `n`. `P` is the largest prime of `n`, and `N` the next prime after `P`.

## Tools
1. **Shape** (Ramanujan; Lean proof adapted from Wildberger & Sood, Palomar
   PALOMAR-2026-12-21-000089). In a highly composite number the exponents do not increase with
   the prime, and no prime below `P` is skipped. (`HUN.factorization_anti_of_hcn`)
2. **Swaps.** In a highly composite number, replacing part of it by something smaller always
   loses divisors. In particular, if `p^k > N` and `k ≤ v_p(n)`, swapping `p^k` for `N` gives
   `2(v_p − k + 1) < v_p + 1`, so **`v_p(n) ≤ 2k − 2`**. (`hcn_newprime_bound`)
3. **Lemma A.** `H(pm) ≥ 2H(m)` for `m > 1`: the divisors of `m` are all proper divisors of `pm`,
   and they add up to `2H(m)`. (`lemmaA_pow`)
4. **Lemma C.** For a prime `q ∤ m` and any prime `r`: **`H(qm) ≤ (v_r(m) + 1) · H(rm)`**.
   Take an ordered factorization of `m` with `k` factors. A new prime `q` can join it in
   `2k + 1` ways: it can multiply one of the `k` factors, or stand alone in one of the `k + 1`
   gaps. This counts every factorization of `qm` exactly once. Doing the same with `r` gives
   factorizations of `rm`, and each one is reached at most `v_r(m) + 1` times: once for each of its factors that `r` divides. (`lemmaC`, proved by induction in Lean.)
5. **The test.** Suppose `q` appears once in `n`, `2^j r < q` and `v_r(n) + 1 ≤ 2^j`. Then
   `2^j · r · (n/q)` is smaller than `n`, and by Lemmas A and C its `H` is at least `H(n)`. So
   **`n` is not a rank record**. (`not_rankRecord_of_C`)

## Step 1: the largest prime appears once, unless `n` is 4 or 36 (`top_exp`)
Suppose `v_P(n) ≥ 2`. Bertrand gives `P < N < 2P`.
- Tool 2 with `p = P`, `k = 2` (`P² > N`): `v_P = 2`. If `P = 2`, then `n = 4`.
- Swap `2P` for `N` (smaller, since `N < 2P`): it must lose divisors, which forces `v_2 ≤ 2`.
  By the shape, every exponent is then 2.
- If `P = 3`, then `n = 36`. If `P = 5`, then `n = 900`, but 720 is smaller and has 30 > 27 divisors.
- If `P ≥ 7`, swap `5P` for `2N` (smaller, since `2N < 5P`). That turns `2²·5²·P²` into
  `2³·5·P·N`, which multiplies the number of divisors by 32/27: impossible.

## Step 2: largest prime above 32 (`big_case`)
Take `2^s < P < 2^(s+1)`, so `s ≥ 5`. Then `N < 2P < 2^(s+2)`, and Tool 2 with `k = s + 2` gives
`v_2(n) ≤ 2s + 2`. Since `2s + 3 ≤ 2^(s−1)` for `s ≥ 5`, the test applies with `r = 2`,
`j = s − 1` (`2^(s−1) · 2 = 2^s < P`). So `n` is not a rank record.

## Step 3: largest prime 31 or less (`RankHand.searchL`, `HandCerts.lean`)
Now `P` appears once. For each prime `p < P`, its exponent `a` satisfies:
- `a ≥ 1` (shape);
- **`a ≥ 2^j` whenever `2^j p < P`** (otherwise the test applies);
- `a ≤ 2k − 2` for the least `k` with `p^k > N` (Tool 2).

| `P` | exponents of 2, 3, 5, 7, 11, 13, ... (from the bounds) | numbers | then |
|---|---|---|---|
| 31, 29 | the exponent of 3 must be at least 8 (`2³·3 < P`) and at most 6 (`3⁴ > N`) | 0 | |
| 23 | 8; 4–6; 4; 2; 2; 1–2; 1–2; 1–2 | 12 | swap `5·11` for 29: none left |
| 19 | 8; 4; 2; 2; 1–2; 1–2; 1–2 | 4 | swap `2²·7` for 23: none left |
| 17 | 8; 4; 2; 2; 1–2; 1–2 | 3 | swap `2²·7` for 19: none left |
| 13 | 4–8; 4; 2; 1–2; 1–2 | 15 | swap `2·3²` or `3·7` for 17: 1 left |
| 11 | 4–6; 2–4; 2; 1–2 | 18 | swap `2·7` or `3·5` for 13: 3 left |
| 7 | 2–6; 2–4; 1–2 | 24 | swap `3·5` for 11: 17 left |
| 5 | 2–4; 1–2 | 6 | |
| 3 | 1–4 | 4 | |
| 2 | (`n = 2`) | 1 | |

(Exponents must also be non-increasing, which is what leaves these counts.) That leaves 32 numbers.
Eight of them are answers: 6, 12, 24, 48, 120, 240, 360, 720. Each of the other 24 loses to a
smaller number, which has at least as many divisors (so the number is not highly composite) or
at least as many ordered factorizations (so it is not a rank record):

| `P` | number | compare | smaller number | counts |
|---|---|---|---|---|
| 2 | 2 | ordered factorizations | 1 | 1 ≥ 1 |
| 5 | 60 = 2²·3·5 | ordered factorizations | 48 = 2⁴·3 | 48 ≥ 44 |
| 5 | 180 = 2²·3²·5 | ordered factorizations | 144 = 2⁴·3² | 208 ≥ 176 |
| 7 | 1,260 = 2²·3²·5·7 | ordered factorizations | 720 = 2⁴·3²·5 | 1,888 ≥ 1,460 |
| 7 | 2,520 = 2³·3²·5·7 | ordered factorizations | 2,304 = 2⁸·3² | 8,192 ≥ 5,740 |
| 7 | 5,040 = 2⁴·3²·5·7 | ordered factorizations | 4,320 = 2⁵·3³·5 | 25,440 ≥ 20,128 |
| 7 | 6,300 = 2²·3²·5²·7 | divisors | 5,040 = 2⁴·3²·5·7 | 60 ≥ 54 |
| 7 | 7,560 = 2³·3³·5·7 | ordered factorizations | 4,320 = 2⁵·3³·5 | 25,440 ≥ 24,924 |
| 7 | 10,080 = 2⁵·3²·5·7 | ordered factorizations | 8,640 = 2⁶·3³·5 | 76,864 ≥ 65,248 |
| 7 | 12,600 = 2³·3²·5²·7 | divisors | 10,080 = 2⁵·3²·5·7 | 72 ≥ 72 |
| 7 | 15,120 = 2⁴·3³·5·7 | ordered factorizations | 13,824 = 2⁹·3³ | 106,496 ≥ 95,328 |
| 7 | 20,160 = 2⁶·3²·5·7 | ordered factorizations | 17,280 = 2⁷·3³·5 | 222,528 ≥ 199,616 |
| 7 | 25,200 = 2⁴·3²·5²·7 | ordered factorizations | 23,040 = 2⁹·3²·5 | 280,576 ≥ 132,928 |
| 7 | 30,240 = 2⁵·3³·5·7 | divisors | 27,720 = 2³·3²·5·7·11 | 96 ≥ 96 |
| 7 | 45,360 = 2⁴·3⁴·5·7 | ordered factorizations | 41,472 = 2⁹·3⁴ | 503,296 ≥ 393,648 |
| 7 | 50,400 = 2⁵·3²·5²·7 | ordered factorizations | 46,080 = 2¹⁰·3²·5 | 704,512 ≥ 468,352 |
| 7 | 60,480 = 2⁶·3³·5·7 | divisors | 55,440 = 2⁴·3²·5·7·11 | 120 ≥ 112 |
| 7 | 90,720 = 2⁵·3⁴·5·7 | divisors | 83,160 = 2³·3³·5·7·11 | 128 ≥ 120 |
| 7 | 100,800 = 2⁶·3²·5²·7 | divisors | 83,160 = 2³·3³·5·7·11 | 128 ≥ 126 |
| 7 | 181,440 = 2⁶·3⁴·5·7 | divisors | 166,320 = 2⁴·3³·5·7·11 | 160 ≥ 140 |
| 11 | 277,200 = 2⁴·3²·5²·7·11 | ordered factorizations | 201,600 = 2⁷·3²·5²·7 | 4,842,560 ≥ 1,810,048 |
| 11 | 554,400 = 2⁵·3²·5²·7·11 | ordered factorizations | 403,200 = 2⁸·3²·5²·7 | 14,569,472 ≥ 6,928,000 |
| 11 | 1,108,800 = 2⁶·3²·5²·7·11 | divisors | 1,081,080 = 2³·3³·5·7·11·13 | 256 ≥ 252 |
| 13 | 32,432,400 = 2⁴·3⁴·5²·7·11·13 | ordered factorizations | 19,958,400 = 2⁷·3⁴·5²·7·11 | 3,274,521,536 ≥ 893,108,448 |

Together with 1, 4 and 36, this gives the eleven, which are all highly composite rank records
(`eleven_hcn_rankRecord`). To check that one of them beats every smaller number, on divisors
and on `H`, only a few dozen smaller numbers are needed. Both counts depend only on the exponents,
not on which primes carry them, and moving a larger exponent onto a smaller prime gives a smaller
number with the same counts. So the first number to reach any value has exponents that go down
along 2, 3, 5, 7, …; below 720 these are the numbers `2^a 3^b 5^c 7^d` with `a ≥ b ≥ c ≥ d`. ∎

## The final bosses (`HcnRankRecords.finalBoss_iff`)
Start from the **highly useful numbers**: highly composite and highly nested, that is, with more
highly composite divisors than any smaller number (Vandermast, OEIS A181806). Each round is the list of record holders:
the numbers divisible by more numbers of the previous round than any smaller number (new
numbers can join: 30,240 enters round 1). A **final boss** is a rank record that stays on the list in every round.

**Theorem.** The final bosses are exactly **1, 4, 12, 24, 48, 240, 720**.

*Proof.* Being a rank record is a separate test (without it, 2 and 5040 would stay in every round). A final boss is highly composite (round 0) and a rank record, so by the theorem above it
is one of the eleven, all at most 720. Below 720 every round is known exactly, and no number above 720 can change it,
since only divisors count:
- Round 0 (highly useful): 1, 2, 4, 12, 24, 48, 120, 240, 360, 720.
- Round 1: 1, 2, 4, 12, 24, 48, 240, 720. 120 drops out: six round-0 numbers divide it, but six
  already divide 48. 360 drops out: seven divide it, against eight for 240.
- Each number of round 1 divides the next, so every later round is the same below 720.

So the eleven numbers that are on the list in every round are 1, 4, 12, 24, 48, 240, 720 (6 and 36
are not highly nested; 120 and 360 drop out in round 1). ∎

This does not need the full list of highly useful numbers, which is not known to be complete.

## Credits
- T. Fink, *Recursively divisible numbers*, arXiv:1912.07979v1 (2019), Question 9, asked for the
  largest number that is both highly composite and recursively highly composite, and suggested 720.
  Fink's recursive divisor count is `2H(n)` for `n > 1` but 1 at `n = 1`, so his recursively
  highly composite numbers are the rank records and 2. So the numbers that are highly composite and
  recursively highly composite are the eleven and 2, and the largest is 720, as he suggested.
- M. Vandermast, OEIS A181806 (2010): the highly nested numbers.
- M. Deléglise, M. O. Hernane and J.-L. Nicolas, *Grandes valeurs et nombres champions de la
  fonction arithmétique de Kalmár*, J. Number Theory 128 (2008), 1676–1716, call rank records
  K-champions and list the first 40. Their Théorème 5 implies that only finitely many are highly
  composite (they don't state it).
- Ramanujan's shape of highly composite numbers, in Lean by Tyler Wildberger and Anugya Sood.

## Files
- `HcnRankRecords/Basic.lean`: the definitions and Tool 1.
- `HcnRankRecords/RankRecords.lean`, `RankFormula.lean`: `H`, Lemma A, Tool 2, and computing `H`.
- `HcnRankRecords/Shape.lean`: only the shape of the exponents matters; the check of the eleven.
- `HcnRankRecords/RankLemmaC.lean`: Lemma C, the test, Step 1, Step 2.
- `HcnRankRecords/RankShort.lean`, `RankSmall.lean`, `RankHand.lean`, `HandCerts.lean`, `RankHandMain.lean`: Step 3 and the theorem.
- `HcnRankRecords/FinalBoss.lean`: the final bosses.
- `scripts/gen_hand.py`: generates `HandCerts.lean` and the table above.
