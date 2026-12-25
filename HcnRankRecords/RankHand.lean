module

public import Mathlib
public import HcnRankRecords.RankShort

@[expose] public section

/-!
# The finite part, one largest prime at a time

Let `n` be highly composite and a rank record, with largest prime `P = Q L ≤ 31` appearing once
(`top_exp` handles the rest). For each smaller prime `p = Q i`, its exponent `a` satisfies
(`coordOK`):

* `a ≥ 1` (no prime below `P` is skipped);
* `a ≥ 2^j` whenever `2^j p < P` (Lemma C, `not_rankRecord_of_C`);
* `2 (a - k + 1) < a + 1` whenever `k ≤ a` and `p^k` exceeds the next prime `N = Q (L+1)`
  (swap `p^k` for `N`, `hcn_newprime_bound`).

`searchL L` runs through the non-increasing exponent vectors allowed by these bounds, for each
`L ≤ 10`: 87 numbers in all. Each needs a certificate (`leafCheck`): one of the eleven, a smaller
number with at least as many divisors (55 of them are a single swap of small primes for `N`),
or a smaller number with at least as many ordered factorizations.
-/

namespace RankHand
open RankRecords
open RankShort Finset

/-- The bounds on the exponent `a` of the `i`-th prime, when the largest prime is `Q L`. -/
def coordOK (L i a : ℕ) : Bool :=
  decide (1 ≤ a) &&
  (List.range 6).all (fun j => decide (2 ^ j * Q i < Q L → 2 ^ j ≤ a)) &&
  (List.range 7).all (fun k => decide (Q (L + 1) < Q i ^ k → k ≤ a → 2 * (a - k + 1) < a + 1))

/-- The exponent vector over the primes up to 37: `pre`, then `1` for `Q L`, then zeros. -/
def leafVec (L : ℕ) (pre : List ℕ) : List ℕ :=
  (List.range 11).map (fun t => if t < L then pre.getD t 0 else if t = L then 1 else 0) ++ [0]

def searchL (L : ℕ) : ℕ → List ℕ → ℕ → List Cert → Option (List Cert)
  | 0, pre, _, cs => match cs with
    | [] => none
    | c :: cs' => if leafCheck (leafVec L pre) c then some cs' else none
  | k + 1, pre, prev, cs => (List.range (prev + 1)).foldl
      (fun acc a => acc.bind fun cs =>
        if coordOK L pre.length a then searchL L k (pre ++ [a]) a cs else some cs)
      (some cs)

/-- All largest primes up to 31 in turn, the certificates consumed in order. -/
def searchAll (cs : List Cert) : Option (List Cert) :=
  (List.range 11).foldl (fun acc L => acc.bind (searchL L L [] 10)) (some cs)

theorem searchL_sound (L : ℕ) (e : ℕ → ℕ) (hanti : ∀ i, e (i + 1) ≤ e i)
    (hc : ∀ i, i < L → coordOK L i (e i) = true) :
    ∀ k m prev cs cs', m + k = L → (0 < k → e m ≤ prev) →
      searchL L k ((List.range m).map e) prev cs = some cs' →
      ∃ c, leafCheck (leafVec L ((List.range L).map e)) c = true := by
  intro k
  induction k with
  | zero =>
    intro m prev cs cs' hm _ h
    simp only [Nat.add_zero] at hm
    subst hm
    unfold searchL at h
    match cs, h with
    | c :: _, h =>
      refine ⟨c, ?_⟩
      by_contra hc'
      simp [hc'] at h
  | succ k ih =>
    intro m prev cs cs' hm hprev h
    unfold searchL at h
    have hmem : e m ∈ List.range (prev + 1) :=
      List.mem_range.mpr (by have := hprev (by omega); omega)
    obtain ⟨c, c', hstep⟩ := foldl_bind_some _ _ cs cs' h (e m) hmem
    have hloc : coordOK L ((List.range m).map e).length (e m) = true := by
      simp only [List.length_map, List.length_range]; exact hc m (by omega)
    simp only [hloc, if_true] at hstep
    have hpre : (List.range m).map e ++ [e m] = (List.range (m + 1)).map e := by
      simp [List.range_succ]
    rw [hpre] at hstep
    exact ih (m + 1) (e m) c c' (by omega) (fun _ => hanti m) hstep

theorem leafVec_eq (L : ℕ) (e : ℕ → ℕ) (hL1 : e L = 1) (hz : ∀ t, L < t → t < 11 → e t = 0) :
    leafVec L ((List.range L).map e) = (List.range 11).map e ++ [0] := by
  unfold leafVec
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  split_ifs with h1 h2
  · exact getD_range_map e h1
  · rw [h2, hL1]
  · exact (hz t (by omega) ht).symm

theorem Q_le_31 : ∀ L, L < 11 → Q L ≤ 31 := by decide

end RankHand
