module

public import Mathlib
public import HcnRankRecords.RankLemmaC
public import HcnRankRecords.RankSmall

@[expose] public section

/-!
# Primes up to 37 and the certificates

`Q i` is the `i`-th prime (`Q 0 = 2`, …, `Q 11 = 37`). A certificate (`Cert`) for an exponent
vector says why that number is one of the eleven or is not a highly composite rank record:

* `eleven`: the number is one of the eleven;
* `lemC L j i`: Lemma C applies (`Q L` appears once, `2^j Q i < Q L`, `v_{Q i} + 1 ≤ 2^j`);
* `top2 L`: the largest prime `Q L` appears at least twice (so the number is 4 or 36);
* `hcn g`: a smaller number with at least as many divisors (so it is not highly composite);
* `exact g`: a smaller number with at least as many ordered factorizations (checked with `Hc`).

`leafCheck` checks a certificate by computation.
-/

namespace RankShort
open RankRecords Finset

/-- The primes up to 37. -/
def pr12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

abbrev Q (i : ℕ) : ℕ := pr12.getD i 0

theorem pr12_prime : ∀ q ∈ pr12, q.Prime := by
  intro q hq
  simp only [pr12, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem pr12_nodup : pr12.Nodup := by decide

theorem pr12_length : pr12.length = 12 := rfl

theorem Q_prime {i : ℕ} (hi : i < 12) : (Q i).Prime :=
  pr12_prime _ (by simp only [Q, List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_getElem (by
    rw [pr12_length]; exact hi)]; simp)

theorem Q_strict : ∀ i, i < 12 → ∀ j, j < 12 → i < j → Q i < Q j := by decide

theorem prime_le_31_mem : ∀ r, r ≤ 31 → r.Prime → r ∈ pr12 := by
  intro r hr hp
  interval_cases r <;> first | decide | (exfalso; norm_num at hp)

theorem idx_of_mem : ∀ r, r < 32 → r ∈ pr12 → ∃ k, k < 11 ∧ Q k = r := by decide

/-! ## Certificates -/

inductive Cert
  | hcn (g : List ℕ)
  | eleven
  | exact (g : List ℕ)
  | lemC (L j i : ℕ)
  | top2 (L : ℕ)

def leafCheck (v : List ℕ) : Cert → Bool
  | .hcn g => decide (g.length ≤ prc.length) && decide (valL prc g < valL pr12 v) &&
      decide (Tv v 2 ≤ Tv g 2)
  | .eleven => decide (valL pr12 v ∈ eleven)
  | .exact g => decide (g.length ≤ prc.length) && decide (valL prc g < valL pr12 v) &&
      decide (Hc v ≤ Hc g)
  | .lemC L j i => decide (L < 11) && decide (i < 11) && decide (v.getD L 0 = 1) &&
      decide (2 ^ j * Q i < Q L) && decide (v.getD i 0 + 1 ≤ 2 ^ j)
  | .top2 L => decide (L < 11) && decide (2 ≤ v.getD L 0) &&
      (List.range 11).all (fun k => decide (L < k → v.getD k 0 = 0))

/-! ## From exponent vectors to numbers -/

theorem eq_valL_pr12 {n : ℕ} (hn : n ≠ 0) (hsub : n.primeFactors ⊆ pr12.toFinset) :
    valL pr12 (pr12.map n.factorization) = n := by
  rw [valL_map, ← List.prod_toFinset _ pr12_nodup]
  exact prod_pow_factorization_of_subset hn hsub

theorem pr12_map_eq (f : ℕ → ℕ) :
    pr12.map f = (List.range 11).map (fun i => f (Q i)) ++ [f 37] := by
  simp [pr12, Q, List.range_succ]

theorem getD_v (e : ℕ → ℕ) {k : ℕ} (hk : k < 11) :
    ((List.range 11).map e ++ [0]).getD k 0 = e k := by
  rw [List.getD_append _ _ _ _ (by simpa using hk)]
  exact getD_range_map e hk

end RankShort
