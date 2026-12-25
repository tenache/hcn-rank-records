module

public import Mathlib
public import HcnRankRecords.HandCerts
public import HcnRankRecords.Shape

@[expose] public section

/-!
# The classification, by the per-prime argument

A number is both highly composite and a rank record (more ordered factorizations than every
smaller number) exactly when it is one of 1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720.

* `top_exp`: the largest prime `P` appears once, unless the number is 4 or 36.
* `P > 32`: Lemma C and the next-prime bound (`big_case`, `RankLemmaC.lean`).
* `P ≤ 31`: the bounds of `RankHand.coordOK` leave 87 numbers, each with a certificate
  (`HandCerts.lean`).
-/

namespace RankHand
open RankRecords
open RankShort Finset

theorem small_case (n L : ℕ) (hn : HUN.IsHCN n) (hrec : IsRankRecord n) (hL : L < 11)
    (hPn : Q L ∣ n) (hmax : ∀ r, r.Prime → r ∣ n → r ≤ Q L)
    (he1 : n.factorization (Q L) = 1) : n ∈ eleven := by
  have hn0 : n ≠ 0 := hn.1.ne'
  have hQL := Q_le_31 L hL
  have hsm : ∀ r, r.Prime → r ∣ n → r ≤ 31 := fun r hr hrn => (hmax r hr hrn).trans hQL
  set e : ℕ → ℕ := fun i => n.factorization (Q i) with he
  have h37 : n.factorization 37 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by
      have := hsm 37 (by norm_num) h; omega
  have hsub : n.primeFactors ⊆ pr12.toFinset := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    exact List.mem_toFinset.mpr
      (prime_le_31_mem r (hsm r hrp (Nat.dvd_of_mem_primeFactors hr)) hrp)
  set v := (List.range 11).map e ++ [0] with hvdef
  have hv : pr12.map n.factorization = v := by rw [pr12_map_eq, h37]
  have hval : valL pr12 v = n := by rw [← hv]; exact eq_valL_pr12 hn0 hsub
  have hvlen : v.length = 12 := by simp [hvdef]
  have hanti : ∀ i, e (i + 1) ≤ e i := by
    intro i
    by_cases hi : i < 11
    · exact HUN.factorization_anti_of_hcn hn (Q_prime (by omega)) (Q_prime (by omega))
        (Q_strict i (by omega) (i + 1) (by omega) (by omega))
    · have hQ : Q (i + 1) = 0 := by
        simp only [Q, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by rw [pr12_length]; omega)]
        rfl
      simp only [he, hQ, Nat.factorization_zero_right]
      exact Nat.zero_le _
  have h2 : e 0 ≤ 10 := by
    by_contra hlt
    have hb := hcn_newprime_bound (n := n) (p := 2) (q' := 37) (k := 6) hn Nat.prime_two
      (by norm_num) (fun h => by have := hsm 37 (by norm_num) h; omega) rfl
      (by change 6 ≤ e 0; omega) (by norm_num)
    change 2 * (e 0 - 6 + 1) < e 0 + 1 at hb
    omega
  have hz : ∀ t, L < t → t < 11 → e t = 0 := by
    intro t hLt ht
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := hmax _ (Q_prime (by omega)) h
    have := Q_strict L (by omega) t (by omega) hLt
    omega
  have hN := Q_prime (show L + 1 < 12 by omega)
  have hNn : ¬ Q (L + 1) ∣ n := fun h => by
    have := hmax _ hN h
    have := Q_strict L (by omega) (L + 1) (by omega) (by omega)
    omega
  have hcoord : ∀ i, i < L → coordOK L i (e i) = true := by
    intro i hi
    have hQi := Q_prime (show i < 12 by omega)
    have hlt := Q_strict i (by omega) L (by omega) hi
    unfold coordOK
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hdvd := HUN.ramanujan_no_skipped_prime hn hQi (Q_prime (by omega)) hlt.le hPn
      exact (hQi.dvd_iff_one_le_factorization hn0).mp hdvd
    · intro j _ hj
      by_contra hcon
      exact not_rankRecord_of_C hn0 (Q_prime (by omega)) hQi he1 hj
        (by show e i + 1 ≤ 2 ^ j; omega) hrec
    · intro k _ hk hka
      exact hcn_newprime_bound hn hQi hN hNn rfl hka hk
  obtain ⟨cs', hcs'⟩ := Option.isSome_iff_exists.mp allHand
  unfold searchAll at hcs'
  obtain ⟨c0, c0', hL0⟩ :=
    foldl_bind_some (fun L => searchL L L [] 10) (List.range 11) certsH cs' hcs' L
      (List.mem_range.mpr hL)
  have hpre : (List.range 0).map e = [] := by simp
  obtain ⟨c, hc⟩ := searchL_sound L e hanti hcoord L 0 10 c0 c0' (by omega) (fun _ => h2)
    (by rw [hpre]; exact hL0)
  rw [leafVec_eq L e he1 hz, ← hvdef] at hc
  cases c with
  | hcn g =>
    simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlen, hlt⟩, hd⟩ := hc
    rw [hval] at hlt
    have h1 := divisorCount_valL prc g prc_prime prc_nodup hlen
    have h2 := divisorCount_valL pr12 v pr12_prime pr12_nodup (by rw [hvlen, pr12_length])
    rw [hval] at h2
    have := hn.2 _ hlt
    omega
  | eleven =>
    simp only [leafCheck, decide_eq_true_eq] at hc
    rwa [hval] at hc
  | exact g =>
    simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlen, hlt⟩, hH⟩ := hc
    rw [hval] at hlt
    have h1 := H_valL prc g prc_prime prc_nodup hlen
    have h2 := H_valL pr12 v pr12_prime pr12_nodup (by rw [hvlen, pr12_length])
    rw [hval] at h2
    have := hrec _ (valL_pos prc g prc_prime) hlt
    omega
  | lemC L' j i =>
    simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hL', hi⟩, h1⟩, hlt⟩, hj⟩ := hc
    rw [getD_v e hL'] at h1
    rw [getD_v e hi] at hj
    exact absurd hrec (not_rankRecord_of_C hn0 (Q_prime (by omega)) (Q_prime (by omega)) h1 hlt hj)
  | top2 L' =>
    simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hc
    obtain ⟨⟨hL', h2L⟩, hzero⟩ := hc
    rw [getD_v e hL'] at h2L
    -- `Q L'` has exponent at least 2, so `L' ≠ L`; and `e L = 1` forces `L ≤ L'`, so `L < L'`
    have hne : L' ≠ L := by rintro rfl; change 2 ≤ e L' at h2L; simp only [he] at h2L; omega
    by_cases hLL : L' < L
    · have := hzero L (by omega) hLL
      rw [getD_v e hL] at this
      simp only [he] at this
      omega
    · have := hz L' (by omega) hL'
      change 2 ≤ e L' at h2L
      omega

/-- **The classification.** A number is highly composite and a rank record exactly when it is
one of 1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720. -/
theorem classification (n : ℕ) : HUN.IsHCN n ∧ IsRankRecord n ↔ n ∈ eleven := by
  constructor
  · rintro ⟨hn, hrec⟩
    have hn0 : n ≠ 0 := hn.1.ne'
    by_cases h1 : n = 1
    · rw [h1]; decide
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨q, hqmem, hmaxq⟩ : ∃ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, r ≤ q :=
      ⟨_, Finset.max'_mem _ hne, fun r hr => Finset.le_max' _ r hr⟩
    obtain ⟨hq, hqn, -⟩ := Nat.mem_primeFactors.mp hqmem
    have hmax : ∀ r, r.Prime → r ∣ n → r ≤ q := fun r hr hrn =>
      hmaxq r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩)
    rcases top_exp hn hq hqn hmax with he | h4 | h36
    · by_cases hq32 : 32 < q
      · exact absurd hrec (big_case hn hq hmax he hq32)
      · have hq31 : q ≤ 31 := by
          have : q ≠ 32 := by rintro rfl; norm_num at hq
          omega
        obtain ⟨L, hL, hQL⟩ := idx_of_mem q (by omega) (prime_le_31_mem q hq31 hq)
        rw [← hQL] at hmax hqn he
        exact small_case n L hn hrec hL hqn hmax he
    · rw [h4]; decide
    · rw [h36]; decide
  · intro h
    exact ⟨hcn_eleven n h, rankRecords_eleven n h⟩

end RankHand

#print axioms RankHand.classification
