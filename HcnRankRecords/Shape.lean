module

public import Mathlib
public import HcnRankRecords.RankLemmaC
public import HcnRankRecords.RankSmall

@[expose] public section

/-!
# Only the shape of the exponents matters

`T j n` (the ordered `j`-tuples with product `n`) depends only on the exponents of `n`: it is a
product of one binomial coefficient per prime. So swapping the exponents of two primes keeps
every `T j`, and with them `H` (through `u`) and the number of divisors (`T 2`). Putting the
larger exponent on the smaller prime makes the number smaller.

So when we check that `N` beats every smaller number, on `H` or on divisors, only the smaller
numbers with non-increasing exponents along 2, 3, 5, … need to be checked. Below 720 these are
the numbers `2^a 3^b 5^c 7^d` with `a ≥ b ≥ c ≥ d`, a few dozen of them (`shapeOK`). This is how
`rankRecords_eleven` and `hcn_eleven` check the eleven numbers.
-/

namespace RankRecords
open Finset

/-! ## Swapping two exponents -/

/-- `u k n` is determined by the values `T j n`. -/
theorem u_congr {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') (hT : ∀ j, T j n = T j n') :
    ∀ k, u k n = u k n' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 := T_eq_sum_u k n hn
    have h2 := T_eq_sum_u k n' hn'
    rw [Finset.sum_range_succ, Nat.choose_self, one_mul] at h1 h2
    have hs : ∑ i ∈ range k, k.choose i * u i n = ∑ i ∈ range k, k.choose i * u i n' :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
    have := hT k
    omega

theorem H_congr {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') (hT : ∀ j, T j n = T j n') :
    H n = H n' := by
  rw [H_eq_sum_u n hn (Ω n + Ω n') (by omega), H_eq_sum_u n' hn' (Ω n + Ω n') (by omega)]
  exact Finset.sum_congr rfl fun k _ => u_congr hn hn' hT k

theorem divisorCount_congr {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') (hT : ∀ j, T j n = T j n') :
    HUN.divisorCount n = HUN.divisorCount n' := by
  rw [HUN.divisorCount, HUN.divisorCount, ← T_two hn, ← T_two hn', hT 2]

/-- Swapping the exponents of two primes keeps every `T j`. -/
theorem T_swap {p q a b r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpr : ¬ p ∣ r) (hqr : ¬ q ∣ r) (j : ℕ) :
    T j (p ^ a * (q ^ b * r)) = T j (p ^ b * (q ^ a * r)) := by
  have cop : ∀ x y, Nat.Coprime (p ^ x) (q ^ y * r) := fun x y =>
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hq).mpr hpq))
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpr))
  have cop2 : ∀ y, Nat.Coprime (q ^ y) r := fun y =>
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqr)
  rw [T_mul_coprime j (cop a b), T_mul_coprime j (cop2 b), T_mul_coprime j (cop b a),
    T_mul_coprime j (cop2 a), T_prime_pow hp, T_prime_pow hq, T_prime_pow hp, T_prime_pow hq]
  ring

/-- Split off the powers of two primes. -/
theorem split_two {m p q : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ r, 0 < r ∧ ¬ p ∣ r ∧ ¬ q ∣ r ∧
      m = p ^ m.factorization p * (q ^ m.factorization q * r) := by
  have hm1 : m / p ^ m.factorization p ≠ 0 := (Nat.ordCompl_pos p hm).ne'
  refine ⟨m / p ^ m.factorization p / q ^ (m / p ^ m.factorization p).factorization q,
    Nat.ordCompl_pos q hm1, ?_, Nat.not_dvd_ordCompl hq hm1, ?_⟩
  · intro h
    exact Nat.not_dvd_ordCompl hp hm
      (dvd_trans h (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ q)))
  · have hfq : (m / p ^ m.factorization p).factorization q = m.factorization q := by
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Ne.symm hpq)]
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p,
      ← Nat.ordProj_mul_ordCompl_eq_self (m / p ^ m.factorization p) q]
    rw [hfq]

/-- If a smaller prime has a smaller exponent, swapping the two exponents gives a smaller number
with the same `T j` for every `j`. -/
theorem exists_smaller_of_unsorted {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hab : m.factorization p < m.factorization q) :
    ∃ m', 0 < m' ∧ m' < m ∧ ∀ j, T j m' = T j m := by
  obtain ⟨r, hr, hpr, hqr, hmr⟩ := split_two hm.ne' hp hq hpq.ne
  obtain ⟨k, hk⟩ : ∃ k, m.factorization q = m.factorization p + k + 1 :=
    ⟨m.factorization q - m.factorization p - 1, by omega⟩
  set a := m.factorization p
  set b := m.factorization q
  refine ⟨p ^ b * (q ^ a * r), Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos (pow_pos hq.pos _) hr),
    ?_, fun j => by
    rw [hmr, T_swap hp hq hpq.ne hpr hqr]⟩
  have h1 : p ^ (k + 1) < q ^ (k + 1) := Nat.pow_lt_pow_left hpq (by omega)
  have hpa : 0 < p ^ a * q ^ a * r := Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hr
  have h2 : p ^ a * q ^ a * r * p ^ (k + 1) < p ^ a * q ^ a * r * q ^ (k + 1) :=
    Nat.mul_lt_mul_of_pos_left h1 hpa
  calc p ^ b * (q ^ a * r) = p ^ a * q ^ a * r * p ^ (k + 1) := by rw [hk]; ring
    _ < p ^ a * q ^ a * r * q ^ (k + 1) := h2
    _ = m := by rw [hmr, hk]; ring

/-! ## Numbers with sorted exponents below 720 -/

/-- Non-increasing exponents along the primes. -/
def SortedExp (m : ℕ) : Prop :=
  ∀ p q, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p

theorem pow_factorization_lt {m p : ℕ} (hm : 0 < m) (hp : 2 ≤ p) {N k : ℕ} (hmN : m < N)
    (hk : N ≤ p ^ k) : m.factorization p < k := by
  by_contra h
  have h1 : p ^ m.factorization p ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
  have h2 : p ^ k ≤ p ^ m.factorization p := Nat.pow_le_pow_right (by omega) (not_lt.mp h)
  omega

/-- A number below 720 with sorted exponents is `2^a 3^b 5^c 7^d`, `a ≥ b ≥ c ≥ d`. -/
theorem sorted_below_720 {m : ℕ} (hm : 0 < m) (hm720 : m < 720) (hs : SortedExp m) :
    ∃ a b c d, a < 10 ∧ b < 6 ∧ c < 5 ∧ d < 4 ∧ b ≤ a ∧ c ≤ b ∧ d ≤ c ∧
      m = valL [2, 3, 5, 7] [a, b, c, d] := by
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  -- every prime factor is at most 7
  have hsub : m.primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨h2, h3, h5, h7⟩ := hnot
    have hr7 : 7 < r := by
      by_contra hle
      have h2le := hrp.two_le
      interval_cases r <;> first | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h5 rfl).elim | exact (h7 rfl).elim | norm_num at hrp
    have hvr : 1 ≤ m.factorization r := (hrp.dvd_iff_one_le_factorization hm.ne').mp hrd
    have hmem : ∀ p, p.Prime → p < r → p ∈ m.primeFactors := fun p hp hpr =>
      Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hm.ne').mpr
        (le_trans hvr (hs p r hp hrp hpr)), hm.ne'⟩
    have hS : ({2, 3, 5, 7, r} : Finset ℕ) ⊆ m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hmem 2 p2 (by omega)
      · exact hmem 3 p3 (by omega)
      · exact hmem 5 p5 (by omega)
      · exact hmem 7 p7 (by omega)
      · exact hr
    have hdvd : ∏ x ∈ ({2, 3, 5, 7, r} : Finset ℕ), x ∣ m :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hS) (Nat.prod_primeFactors_dvd m)
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_singleton] at hdvd
    have := Nat.le_of_dvd hm hdvd
    omega
  refine ⟨m.factorization 2, m.factorization 3, m.factorization 5, m.factorization 7,
    pow_factorization_lt hm (by norm_num) hm720 (by norm_num),
    pow_factorization_lt hm (by norm_num) hm720 (by norm_num),
    pow_factorization_lt hm (by norm_num) hm720 (by norm_num),
    pow_factorization_lt hm (by norm_num) hm720 (by norm_num),
    hs 2 3 p2 p3 (by norm_num), hs 3 5 p3 p5 (by norm_num), hs 5 7 p5 p7 (by norm_num), ?_⟩
  have := prod_pow_factorization_of_subset hm.ne' hsub
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton] at this
  simp only [valL, mul_one]
  exact this.symm

/-! ## The check -/

/-- Every `2^a 3^b 5^c 7^d < N` with `a ≥ b ≥ c ≥ d` has smaller `H` and fewer divisors than the
number with exponents `eN`. -/
def shapeOK (N : ℕ) (eN : List ℕ) : Bool :=
  (List.range 10).all fun a => (List.range 6).all fun b => (List.range 5).all fun c =>
    (List.range 4).all fun d =>
      !(decide (b ≤ a) && decide (c ≤ b) && decide (d ≤ c) &&
          decide (valL [2, 3, 5, 7] [a, b, c, d] < N)) ||
        (decide (Hc [a, b, c, d] < Hc eN) && decide (Tv [a, b, c, d] 2 < Tv eN 2))

theorem primes2357 : ∀ q ∈ [2, 3, 5, 7], Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

theorem shape_check {N : ℕ} {eN : List ℕ} (hN720 : N ≤ 720) (hlen : eN.length ≤ 4)
    (hN : valL [2, 3, 5, 7] eN = N) (h : shapeOK N eN = true) :
    ∀ m, 0 < m → m < N → H m < H N ∧ HUN.divisorCount m < HUN.divisorCount N := by
  have hnd : [2, 3, 5, 7].Nodup := by decide
  subst hN
  rw [H_valL _ _ primes2357 hnd (by simpa using hlen),
    divisorCount_valL _ _ primes2357 hnd (by simpa using hlen)]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmN
    by_cases hs : SortedExp m
    · obtain ⟨a, b, c, d, ha, hb, hc, hd, hba, hcb, hdc, rfl⟩ :=
        sorted_below_720 hm (by omega) hs
      rw [H_valL _ _ primes2357 hnd (by simp),
        divisorCount_valL _ _ primes2357 hnd (by simp)]
      unfold shapeOK at h
      simp only [List.all_eq_true, List.mem_range] at h
      have := h a ha b hb c hc d hd
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
        Bool.and_eq_false_imp, decide_eq_false_iff_not] at this
      rcases this with h1 | h1
      · exfalso
        exact h1 ⟨⟨hba, hcb⟩, hdc⟩ hmN
      · exact h1
    · simp only [SortedExp, not_forall, not_le] at hs
      obtain ⟨p, q, hp, hq, hpq, hlt⟩ := hs
      obtain ⟨m', hm', hm'm, hT⟩ := exists_smaller_of_unsorted hm hp hq hpq hlt
      rw [← H_congr hm' hm hT, ← divisorCount_congr hm' hm hT]
      exact ih m' hm'm hm' (by omega)

theorem eleven_of_shape {N : ℕ} {eN : List ℕ} (hN720 : N ≤ 720) (hlen : eN.length ≤ 4)
    (hN : valL [2, 3, 5, 7] eN = N) (h : shapeOK N eN = true) :
    IsRankRecord N ∧ HUN.IsHCN N := by
  have hc := shape_check hN720 hlen hN h
  have hNpos : 0 < N := hN ▸ valL_pos _ _ primes2357
  refine ⟨fun m hm hmN => (hc m hm hmN).1, hNpos, fun m hmN => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [HUN.divisorCount, Finset.card_pos, Nat.nonempty_divisors.mpr hNpos.ne']
  · exact (hc m hm hmN).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The eleven are highly composite rank records: each beats the few dozen smaller numbers with
sorted exponents (kernel computation), hence every smaller number. -/
theorem eleven_hcn_rankRecord :
    ∀ n ∈ ({1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720} : Finset ℕ),
      IsRankRecord n ∧ HUN.IsHCN n := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eleven_of_shape (eN := []) (by norm_num) (by simp) (by simp [valL]) (by decide +kernel)
  · exact eleven_of_shape (eN := [2]) (by norm_num) (by simp) (by simp [valL]) (by decide +kernel)
  · exact eleven_of_shape (eN := [1, 1]) (by norm_num) (by simp) (by simp [valL])
      (by decide +kernel)
  · exact eleven_of_shape (eN := [2, 1]) (by norm_num) (by simp) (by simp [valL])
      (by decide +kernel)
  · exact eleven_of_shape (eN := [3, 1]) (by norm_num) (by simp) (by simp [valL])
      (by decide +kernel)
  · exact eleven_of_shape (eN := [2, 2]) (by norm_num) (by simp) (by simp [valL])
      (by decide +kernel)
  · exact eleven_of_shape (eN := [4, 1]) (by norm_num) (by simp) (by simp [valL])
      (by decide +kernel)
  · exact eleven_of_shape (eN := [3, 1, 1]) (by norm_num) (by simp) (by simp [valL])
      (by decide +kernel)
  · exact eleven_of_shape (eN := [4, 1, 1]) (by norm_num) (by simp) (by simp [valL])
      (by decide +kernel)
  · exact eleven_of_shape (eN := [3, 2, 1]) (by norm_num) (by simp) (by simp [valL])
      (by decide +kernel)
  · exact eleven_of_shape (eN := [4, 2, 1]) (by norm_num) (by simp) (by simp [valL])
      (by decide +kernel)

theorem rankRecords_eleven :
    ∀ n ∈ ({1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720} : Finset ℕ), IsRankRecord n :=
  fun n hn => (eleven_hcn_rankRecord n hn).1

theorem hcn_eleven :
    ∀ n ∈ ({1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720} : Finset ℕ), HUN.IsHCN n :=
  fun n hn => (eleven_hcn_rankRecord n hn).2

end RankRecords
