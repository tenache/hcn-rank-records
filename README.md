# Highly composite numbers that are records of ordered factorizations

A Lean 4 proof of this theorem:

> **Theorem.** A number is both highly composite and a rank record exactly when it is one of
> **1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720**.

- A number is **highly composite** when it has more divisors than every smaller number (OEIS A002182).
- `H(n)` is the number of ordered factorizations of `n` into factors greater than 1 (OEIS A074206). For example, `H(12) = 8`: 12, 2·6, 6·2, 3·4, 4·3, 2·2·3, 2·3·2, 3·2·2.
- A **rank record** has a larger `H` than every smaller positive number.

Fink [1] asked for the largest number that is both highly composite and *recursively* highly composite (Question 9 of the 2019 version), and suggested 720. His recursive divisor count is `2H(n)` for `n > 1` and 1 at `n = 1`, so his recursively highly composite numbers are the rank records plus 2. The theorem answers his question: the numbers with both properties are the eleven above and 2, and the largest is 720. Deléglise, Hernane and Nicolas [2] call rank records *K-champions* and computed all of them up to about 5.6 × 10²⁶. Their Theorem 5 implies there are only finitely many that are highly composite: the exponents of a large rank record grow like log N, and those of a highly composite number only like log log N. They don't state this or give the list.

**A second result.** Start from the **highly useful numbers**: highly composite and highly nested, that is, with more highly composite divisors than every smaller number (Vandermast, OEIS A181806 [3]). Each round is the list of record holders for how many numbers of the previous round divide a number. Call a rank record that is on the list in every round a **final boss**.

> **Theorem.** The final bosses are exactly **1, 4, 12, 24, 48, 240, 720**.

This construction is our own, and doesn't need the full list of highly useful numbers, which isn't known to be complete.

**Status:** checked by Lean. No mathematician has reviewed it yet. We don't know whether the result is new (see *Is it new?*).

## The proof in short
The full proof, about two pages, with the Lean name of every step, is in `PROOF.md`.
1. **Tools.** Ramanujan's shape of highly composite numbers; swaps (replacing part of a highly composite number by something smaller always loses divisors); Lemma A, `H(pm) ≥ 2H(m)`; and **Lemma C**, `H(qm) ≤ (v_r(m) + 1)·H(rm)` for a prime `q ∤ m` and any prime `r`. Lemma C counts how a new prime can join an ordered factorization. Together they give a test: if the largest prime `q` appears once, `2^j r < q` and `v_r(n) + 1 ≤ 2^j`, then `2^j · r · (n/q)` is smaller with at least as large an `H`, so `n` is not a rank record.
2. **The largest prime appears once,** unless `n` is 4 or 36 (Bertrand and three swaps).
3. **A largest prime above 32 is impossible:** the test applies with `r = 2`.
4. **Largest prime 31 or less:** the bounds, one largest prime at a time, leave 87 numbers. A single swap rules out 55, which leaves 32. Eight are answers, and each of the other 24 loses to a named smaller number, on divisors or on `H` (the table in `PROOF.md`). Lean checks the same 87 numbers.

The final bosses follow: a final boss is one of the eleven, so it is at most 720, and below 720 every round can be computed exactly.

## Files
| File | What it is |
| --- | --- |
| `Challenge.lean` | The definitions and the two statements, using only Mathlib. This is the file to read |
| `Solution.lean` | The same statements, proved |
| `HcnRankRecords/` | The proof: Ramanujan's shape (`Basic.lean`), `H` and the swaps (`RankRecords.lean`, `RankFormula.lean`), Lemma C and the large case (`RankLemmaC.lean`), the 87 numbers (`RankShort.lean`, `RankSmall.lean`, `RankHand.lean`, `HandCerts.lean`, `RankHandMain.lean`), the check of the eleven by the shape of their exponents (`Shape.lean`), the final bosses (`FinalBoss.lean`) |
| `PROOF.md` | The proof for people |
| `scripts/gen_hand.py` | Generates `HandCerts.lean` and the table in `PROOF.md`. It reads the OEIS b-file of A002182 only to find the smaller numbers; Lean checks every certificate |

Build it with `lake exe cache get` and then `lake build` (Lean and Mathlib v4.37.1). The only `sorry`s are the deliberate ones in `Challenge.lean`. The finite checks use `decide +kernel`, not `native_decide`, and the proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Is it new?
Unknown. Fink [1] asked the question in 2019 and suggested the answer. The 2023 version of his paper no longer lists it and doesn't answer it. Deléglise, Hernane and Nicolas [2] list the first 40 rank records (their values of `H` agree with ours) but don't compare them with highly composite numbers, and their results are asymptotic, with no explicit bound. We found no proof elsewhere. This was a web search, not a full literature review, and we haven't asked a specialist. If you know a reference, please open an issue.

## Who did what
- **Thomas Hibbard** asked the questions that led here, including the final bosses, decided the direction and is responsible for this repository. He isn't a professional mathematician.
- **Claude** (Anthropic's Claude Opus 5.5 and 5.6, in Claude Code) found the proofs, wrote the Lean code and wrote these texts. Separate Claude agents reviewed the proof.

## References
1. T. Fink, *Recursively divisible numbers*, [arXiv:1912.07979](https://arxiv.org/abs/1912.07979) (v1, 2019, Question 9; v2, 2023).
2. M. Deléglise, M. O. Hernane and J.-L. Nicolas, *Grandes valeurs et nombres champions de la fonction arithmétique de Kalmár*, J. Number Theory 128 (2008), 1676–1716, [doi:10.1016/j.jnt.2007.07.003](https://doi.org/10.1016/j.jnt.2007.07.003).
3. M. Vandermast, OEIS [A181806](https://oeis.org/A181806) (2010), the highly nested numbers.
4. S. Ramanujan, *Highly composite numbers*, Proc. London Math. Soc. (2) 14 (1915), 347–409.

## Related Lean work
Ramanujan's shape theorem (`HcnRankRecords/Basic.lean`) is adapted from Tyler Wildberger and Anugya Sood's Palomar entry PALOMAR-2026-12-21-000089 ([repository](https://github.com/TWildberger/jsp-000315-erdos381), Apache-2.0).

## License
Apache 2.0.
