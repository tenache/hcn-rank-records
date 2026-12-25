module

public import Mathlib
public import HcnRankRecords.RankRecords

@[expose] public section

/-!
# Lemma C and the large case

**Lemma C.** For a prime `q ∤ m` and any prime `r`, `H (q m) ≤ (v_r(m) + 1) H (r m)`.
(A new prime `q` can join an ordered factorization of `m` with `k` factors in `2k + 1` ways; the
same insertions of `r` reach each factorization of `r m` at most `v_r(m) + 1` times.)
The proof here is by induction on `m`, from `H n = ∑_{d ∣ n, d < n} H d`.

With Lemma A (`H (2^j x) ≥ 2^j H x`): if `q` appears once in `n`, and `2^j r < q` with
`v_r(n) + 1 ≤ 2^j`, then `2^j r (n / q)` is smaller than `n` with at least as large an `H`, so
`n` is not a rank record (`not_rankRecord_of_C`).

**Top exponent.** In a highly composite `n` the largest prime appears once, unless `n` is
`4` or `36` (`top_exp`).

**Large case.** If the largest prime `P` of a highly composite `n` is above 32, `n` is not a
rank record (`big_case`): with `2^s < P < 2^(s+1)`, the next prime bounds `v_2(n) ≤ 2s + 2`,
and Lemma C applies with `r = 2`, `j = s - 1`.
-/

namespace RankRecords
open Finset

/-- `H (q m) = ∑_{b ∣ m} H b + ∑_{b ∣ m, b < m} H (q b)` for a prime `q ∤ m`. -/
theorem H_prime_mul {q m : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) :
    H (q * m) = ∑ b ∈ m.divisors, H b + ∑ b ∈ m.properDivisors, H (q * b) := by
  have h1 : 1 < q * m := by have := hq.two_le; nlinarith
  have hs := sum_divisors_prime_mul hq hqm hm.ne' H
  have hsplit : ∑ b ∈ m.divisors, H (q * b) = H (q * m) + ∑ b ∈ m.properDivisors, H (q * b) := by
    rw [← Nat.cons_self_properDivisors hm.ne', Finset.sum_cons]
  rw [sum_divisors_H h1, hsplit] at hs
  omega

/-- `H (r m) = ∑_{b ∣ m, b < m} H (r b) + ∑_{d ∣ m, r ∤ d} H d` for a prime `r`. -/
theorem H_prime_mul' {r m : ℕ} (hr : r.Prime) (hm : 0 < m) :
    H (r * m) = ∑ b ∈ m.properDivisors, H (r * b) +
      ∑ d ∈ m.divisors.filter (fun d => ¬ r ∣ d), H d := by
  have h1 : 1 < r * m := by have := hr.two_le; nlinarith
  have hrm0 : r * m ≠ 0 := by positivity
  have himg : (r * m).divisors.filter (fun d => r ∣ d) = m.divisors.image (r * ·) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd, -⟩, ⟨b, rfl⟩⟩
      exact ⟨b, ⟨(Nat.mul_dvd_mul_iff_left hr.pos).mp hd, hm.ne'⟩, rfl⟩
    · rintro ⟨b, ⟨hb, -⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left r hb, hrm0⟩, dvd_mul_right r b⟩
  have hnot : (r * m).divisors.filter (fun d => ¬ r ∣ d) =
      m.divisors.filter (fun d => ¬ r ∣ d) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, hrd⟩
      have hc : d.Coprime r := ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrd).symm
      exact ⟨⟨(Nat.Coprime.dvd_mul_left hc).mp hd, hm.ne'⟩, hrd⟩
    · rintro ⟨⟨hd, -⟩, hrd⟩
      exact ⟨⟨hd.mul_left r, hrm0⟩, hrd⟩
  have hsum : ∑ d ∈ (r * m).divisors, H d =
      ∑ b ∈ m.divisors, H (r * b) + ∑ d ∈ m.divisors.filter (fun d => ¬ r ∣ d), H d := by
    rw [← Finset.sum_filter_add_sum_filter_not (r * m).divisors (fun d => r ∣ d), himg, hnot,
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hr.pos h)]
  have hsplit : ∑ b ∈ m.divisors, H (r * b) = H (r * m) + ∑ b ∈ m.properDivisors, H (r * b) := by
    rw [← Nat.cons_self_properDivisors hm.ne', Finset.sum_cons]
  rw [sum_divisors_H h1, hsplit] at hsum
  omega

/-- The divisors of `m` divisible by `r`, written as `r c` for proper divisors `c`. -/
theorem sum_filter_dvd {r m : ℕ} (hr : r.Prime) (hm : 0 < m) :
    ∑ b ∈ m.divisors.filter (fun d => r ∣ d), H b =
      ∑ c ∈ m.properDivisors, if r * c ∣ m then H (r * c) else 0 := by
  rw [← Finset.sum_filter]
  have himg : m.divisors.filter (fun d => r ∣ d) =
      (m.properDivisors.filter (fun c => r * c ∣ m)).image (r * ·) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.mem_properDivisors, mem_image]
    constructor
    · rintro ⟨⟨hd, -⟩, ⟨c, rfl⟩⟩
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; rw [mul_zero, zero_dvd_iff] at hd; omega
        · exact h
      have hcm : c ∣ m := (dvd_mul_left c r).trans hd
      have hlt : c < m := by
        have := Nat.le_of_dvd hm hd
        have := hr.two_le
        nlinarith
      exact ⟨c, ⟨⟨hcm, hlt⟩, hd⟩, rfl⟩
    · rintro ⟨c, ⟨-, hd⟩, rfl⟩
      exact ⟨⟨hd, hm.ne'⟩, dvd_mul_right r c⟩
  rw [himg, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hr.pos h)]

/-- **Lemma C.** For a prime `q ∤ m` and a prime `r`: `H (q m) ≤ (v_r(m) + 1) H (r m)`. -/
theorem lemmaC {q r : ℕ} (hq : q.Prime) (hr : r.Prime) :
    ∀ m : ℕ, 0 < m → ¬ q ∣ m → H (q * m) ≤ (m.factorization r + 1) * H (r * m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hqm
    have hIH : ∑ b ∈ m.properDivisors, H (q * b) ≤
        ∑ b ∈ m.properDivisors, (b.factorization r + 1) * H (r * b) := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hbm, hblt⟩ := Nat.mem_properDivisors.mp hb
      have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hbm hm
      exact ih b hblt hb0 (fun h => hqm (h.trans hbm))
    have hterm : ∑ c ∈ m.properDivisors, ((if r * c ∣ m then H (r * c) else 0) +
        (c.factorization r + 1) * H (r * c)) ≤
        ∑ c ∈ m.properDivisors, (m.factorization r + 1) * H (r * c) := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨hcm, -⟩ := Nat.mem_properDivisors.mp hc
      have hc0 : c ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hcm; omega
      have hle : c.factorization r ≤ m.factorization r :=
        (Nat.factorization_le_iff_dvd hc0 hm.ne').mpr hcm r
      split_ifs with h
      · have h2 : (r * c).factorization r ≤ m.factorization r :=
          (Nat.factorization_le_iff_dvd (mul_ne_zero hr.ne_zero hc0) hm.ne').mpr h r
        rw [Nat.factorization_mul hr.ne_zero hc0, Finsupp.coe_add, Pi.add_apply,
          hr.factorization_self] at h2
        calc H (r * c) + (c.factorization r + 1) * H (r * c)
            = (c.factorization r + 2) * H (r * c) := by ring
          _ ≤ (m.factorization r + 1) * H (r * c) := Nat.mul_le_mul_right _ (by omega)
      · rw [zero_add]
        exact Nat.mul_le_mul_right _ (by omega)
    rw [Finset.sum_add_distrib] at hterm
    rw [H_prime_mul hq hqm hm, H_prime_mul' hr hm,
      ← Finset.sum_filter_add_sum_filter_not m.divisors (fun d => r ∣ d), sum_filter_dvd hr hm,
      mul_add, Finset.mul_sum]
    have hC : ∑ d ∈ m.divisors.filter (fun d => ¬ r ∣ d), H d ≤
        (m.factorization r + 1) * ∑ d ∈ m.divisors.filter (fun d => ¬ r ∣ d), H d :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- Lemma C used as a test: if `q` appears once in `n`, `2^j r < q` and `v_r(n) + 1 ≤ 2^j`,
then `2^j r (n / q)` is smaller with at least as large an `H`: `n` is not a rank record. -/
theorem not_rankRecord_of_C {n q r j : ℕ} (hn0 : n ≠ 0) (hq : q.Prime) (hr : r.Prime)
    (he : n.factorization q = 1) (hlt : 2 ^ j * r < q) (hj : n.factorization r + 1 ≤ 2 ^ j) :
    ¬ IsRankRecord n := by
  intro hrec
  have hqn : q ∣ n := (hq.dvd_iff_one_le_factorization hn0).mpr (by omega)
  set m := n / q with hmdef
  have hnm : n = q * m := (Nat.mul_div_cancel' hqn).symm
  have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hnm; exact hn0 hnm
  have hmf : m.factorization = n.factorization - q.factorization := Nat.factorization_div hqn
  have hqm : ¬ q ∣ m := by
    intro h
    have h1 := (hq.dvd_iff_one_le_factorization hm0).mp h
    rw [hmf, Finsupp.tsub_apply, hq.factorization_self, he] at h1
    omega
  have hrq : r ≠ q := by
    rintro rfl
    have := Nat.le_mul_of_pos_left r (Nat.two_pow_pos j)
    omega
  have hmr : m.factorization r = n.factorization r := by
    rw [hmf, Finsupp.tsub_apply, hq.factorization]
    simp [Finsupp.single_apply, hrq, Ne.symm hrq]
  have hrm : 1 < r * m := by have := hr.two_le; have : 0 < m := Nat.pos_of_ne_zero hm0; nlinarith
  have hA := lemmaA_pow hrm j
  have hC := lemmaC hq hr m (Nat.pos_of_ne_zero hm0) hqm
  rw [hmr] at hC
  have hsmall : 2 ^ j * (r * m) < n := by
    rw [hnm, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hm0)
  have h1 := hrec _ (by positivity) hsmall
  have h2 : (n.factorization r + 1) * H (r * m) ≤ 2 ^ j * H (r * m) := Nat.mul_le_mul_right _ hj
  rw [← hnm] at hC
  omega

/-! ## The largest prime appears once -/

/-- `n` is the product of `p ^ v_p(n)` over any finite set containing its prime factors. -/
theorem prod_pow_factorization_of_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) : ∏ p ∈ S, p ^ n.factorization p = n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine (Finset.prod_subset hS fun x _ hx => ?_).symm
  have : n.factorization x = 0 :=
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [this, pow_zero]

/-- Bertrand's postulate, in the form used here: a prime `Q` with `P < Q < 2 P`. -/
theorem bertrand_lt {P : ℕ} (hP : P.Prime) : ∃ Q, Q.Prime ∧ P < Q ∧ Q < 2 * P := by
  obtain ⟨Q, hQ, hPQ, hQ2⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
  refine ⟨Q, hQ, hPQ, lt_of_le_of_ne hQ2 ?_⟩
  rintro rfl
  have := (Nat.Prime.eq_one_or_self_of_dvd hQ 2 (dvd_mul_right 2 P))
  have := hP.two_le
  omega

/-- In a highly composite `n` with largest prime `P`, `P` appears once, unless `n` is 4 or 36. -/
theorem top_exp {n P : ℕ} (hn : HUN.IsHCN n) (hP : P.Prime) (hPn : P ∣ n)
    (hmax : ∀ r, r.Prime → r ∣ n → r ≤ P) : n.factorization P = 1 ∨ n = 4 ∨ n = 36 := by
  have hn0 : n ≠ 0 := hn.1.ne'
  have he1 : 1 ≤ n.factorization P := (hP.dvd_iff_one_le_factorization hn0).mp hPn
  by_cases h1 : n.factorization P = 1
  · exact Or.inl h1
  right
  have hP2 := hP.two_le
  obtain ⟨Q, hQ, hPQ, hQ2⟩ := bertrand_lt hP
  have hQn : ¬ Q ∣ n := fun h => by have := hmax Q hQ h; omega
  have hQ0 : n.factorization Q = 0 := Nat.factorization_eq_zero_of_not_dvd hQn
  -- (a) the exponent of `P` is 2
  have he2 : n.factorization P = 2 := by
    have hb := hcn_newprime_bound (k := 2) hn hP hQ hQn rfl (by omega) (by nlinarith)
    omega
  -- `P = 2`: then `n = 4`
  by_cases hP2' : P = 2
  · subst hP2'
    left
    have hS : n.primeFactors ⊆ {2} := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have := hmax r hrp (Nat.dvd_of_mem_primeFactors hr)
      have := hrp.two_le
      simp only [Finset.mem_singleton]; omega
    have := prod_pow_factorization_of_subset hn0 hS
    rw [Finset.prod_singleton, he2] at this
    omega
  have hP3 : 3 ≤ P := by omega
  -- (b) the exponent of 2 is 2: swap `2 P² → P Q`
  have hb2 : 2 ≤ n.factorization 2 := by
    have := HUN.factorization_anti_of_hcn hn Nat.prime_two hP (by omega); omega
  have hb : n.factorization 2 = 2 := by
    by_contra hne
    have hb3 : 3 ≤ n.factorization 2 := by omega
    set b := n.factorization 2 with hbdef
    have hQ2' : Q ≠ 2 := by omega
    have hPQ' : P ≠ Q := by omega
    have hS : ∀ p ∈ ({2, P, Q} : Finset ℕ), p.Prime := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Nat.prime_two
      · exact hP
      · exact hQ
    let e : ℕ → ℕ := fun p => if p = 2 then b else if p = P then 2 else 0
    let f : ℕ → ℕ := fun p => if p = 2 then b - 1 else if p = P then 1 else 1
    have he : ∀ p ∈ ({2, P, Q} : Finset ℕ), n.factorization p = e p := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · simp [e, hbdef]
      · simp [e, hP2', he2]
      · simp [e, hQ2', Ne.symm hPQ', hQ0]
    have h2n : (2 : ℕ) ∉ ({P, Q} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨Ne.symm hP2', Ne.symm hQ2'⟩
    have key := hcn_swap_exponents hn {2, P, Q} hS e f he (by
      rw [Finset.prod_insert h2n, Finset.prod_pair hPQ', Finset.prod_insert h2n,
        Finset.prod_pair hPQ']
      simp only [e, f, if_pos rfl, if_neg hP2', if_neg hQ2', if_neg (Ne.symm hPQ'), pow_one,
        pow_zero, mul_one, eq_self_iff_true, if_true, ↓reduceIte]
      have hpow : 2 ^ b = 2 ^ (b - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      rw [hpow]
      have h0 : 0 < 2 ^ (b - 1) := by positivity
      have : P * Q < 2 * P ^ 2 := by nlinarith
      calc 2 ^ (b - 1) * (P * Q) < 2 ^ (b - 1) * (2 * P ^ 2) := Nat.mul_lt_mul_of_pos_left this h0
        _ = 2 ^ (b - 1) * 2 * P ^ 2 := by ring)
    rw [Finset.prod_insert h2n, Finset.prod_pair hPQ', Finset.prod_insert h2n,
      Finset.prod_pair hPQ'] at key
    simp only [e, f, if_pos rfl, if_neg hP2', if_neg hQ2', if_neg (Ne.symm hPQ'),
      eq_self_iff_true, if_true, ↓reduceIte] at key
    have : b - 1 + 1 = b := by omega
    rw [this] at key
    omega
  -- `P = 3`: `n = 36`
  have hP4 : P ≠ 4 := by rintro rfl; norm_num at hP
  have hP6 : P ≠ 6 := by rintro rfl; norm_num at hP
  rcases (show P = 3 ∨ P = 5 ∨ 7 ≤ P by omega) with hP3' | hP5 | hP7
  · subst hP3'
    right
    have hS : n.primeFactors ⊆ {2, 3} := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have := hmax r hrp (Nat.dvd_of_mem_primeFactors hr)
      have := hrp.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have := prod_pow_factorization_of_subset hn0 hS
    rw [Finset.prod_pair (by norm_num), hb, he2] at this
    omega
  · -- `P = 5`: `n = 900`, but 720 is smaller with more divisors
    subst hP5
    exfalso
    have h3 : n.factorization 3 = 2 := by
      have := HUN.factorization_anti_of_hcn hn Nat.prime_two Nat.prime_three (by norm_num)
      have := HUN.factorization_anti_of_hcn hn Nat.prime_three hP (by norm_num)
      omega
    have hS : n.primeFactors ⊆ {2, 3, 5} := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have := hmax r hrp (Nat.dvd_of_mem_primeFactors hr)
      have := hrp.two_le
      have : r ≠ 4 := by rintro rfl; norm_num at hrp
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have := prod_pow_factorization_of_subset hn0 hS
    rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num), hb, h3, he2] at this
    have h720 := hn.2 720 (by omega)
    rw [← this] at h720
    revert h720
    unfold HUN.divisorCount
    decide +kernel
  · -- `P ≥ 7`: swap `5 P² → 2 P Q` (from `2² 5² P²` to `2³ 5 P Q`)
    exfalso
    have h5 : n.factorization 5 = 2 := by
      have := HUN.factorization_anti_of_hcn hn Nat.prime_two Nat.prime_five (by norm_num)
      have := HUN.factorization_anti_of_hcn hn Nat.prime_five hP (by omega)
      omega
    have hQ2' : Q ≠ 2 := by omega
    have hQ5 : Q ≠ 5 := by omega
    have hP5 : P ≠ 5 := by omega
    have hPQ' : P ≠ Q := by omega
    have hS : ∀ p ∈ ({2, 5, P, Q} : Finset ℕ), p.Prime := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_five
      · exact hP
      · exact hQ
    let e : ℕ → ℕ := fun p => if p = 2 then 2 else if p = 5 then 2 else if p = P then 2 else 0
    let f : ℕ → ℕ := fun p => if p = 2 then 3 else 1
    have he : ∀ p ∈ ({2, 5, P, Q} : Finset ℕ), n.factorization p = e p := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp [e, hb]
      · simp [e, h5]
      · simp [e, hP2', hP5, he2]
      · simp [e, hQ2', hQ5, Ne.symm hPQ', hQ0]
    have h2n : (2 : ℕ) ∉ ({5, P, Q} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by norm_num, Ne.symm hP2', Ne.symm hQ2'⟩
    have h5n : (5 : ℕ) ∉ ({P, Q} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hP5, Ne.symm hQ5⟩
    have key := hcn_swap_exponents hn {2, 5, P, Q} hS e f he (by
      rw [Finset.prod_insert h2n, Finset.prod_insert h5n, Finset.prod_pair hPQ',
        Finset.prod_insert h2n, Finset.prod_insert h5n, Finset.prod_pair hPQ']
      simp only [e, f, if_pos rfl, if_neg hP2', if_neg hQ2', if_neg hP5, if_neg hQ5,
        if_neg (Ne.symm hP5), if_neg (Ne.symm hPQ'), if_neg (show (5 : ℕ) ≠ 2 by norm_num),
        pow_one, pow_zero, mul_one, eq_self_iff_true, if_true, ↓reduceIte]
      nlinarith)
    rw [Finset.prod_insert h2n, Finset.prod_insert h5n, Finset.prod_pair hPQ',
      Finset.prod_insert h2n, Finset.prod_insert h5n, Finset.prod_pair hPQ'] at key
    simp only [e, f, if_pos rfl, if_neg hP2', if_neg hQ2', if_neg hP5, if_neg hQ5,
      if_neg (Ne.symm hP5), if_neg (Ne.symm hPQ'), if_neg (show (5 : ℕ) ≠ 2 by norm_num),
      eq_self_iff_true, if_true, ↓reduceIte] at key
    omega

/-! ## The large case -/

theorem two_mul_add_le_pow : ∀ t : ℕ, 2 * (t + 5) + 3 ≤ 2 ^ (t + 4)
  | 0 => by norm_num
  | t + 1 => by
    have := two_mul_add_le_pow t
    have : 2 ≤ 2 ^ (t + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (t + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show t + 1 + 4 = (t + 4) + 1 by ring, pow_succ]
    omega

/-- **Large case.** A highly composite number whose largest prime `P` is above 32 and appears
once is not a rank record. -/
theorem big_case {n P : ℕ} (hn : HUN.IsHCN n) (hP : P.Prime)
    (hmax : ∀ r, r.Prime → r ∣ n → r ≤ P) (he : n.factorization P = 1) (h32 : 32 < P) :
    ¬ IsRankRecord n := by
  have hn0 : n ≠ 0 := hn.1.ne'
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.log 2 P := ⟨_, rfl⟩
  have hs1 : 2 ^ s ≤ P := by rw [hs]; exact Nat.pow_log_le_self 2 hP.ne_zero
  have hs2 : P < 2 ^ (s + 1) := by rw [hs]; exact Nat.lt_pow_succ_log_self (by norm_num) P
  have hs5 : 5 ≤ s := by
    by_contra h
    have : 2 ^ (s + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsP : 2 ^ s < P := by
    refine lt_of_le_of_ne hs1 fun h => ?_
    have h2 : 2 ∣ P := by
      rw [← h]; exact dvd_pow_self 2 (by omega)
    have := (Nat.Prime.eq_one_or_self_of_dvd hP 2 h2)
    omega
  obtain ⟨Q, hQ, hPQ, hQ2⟩ := bertrand_lt hP
  have hQn : ¬ Q ∣ n := fun h => by have := hmax Q hQ h; omega
  have hQs : Q < 2 ^ (s + 2) := by
    calc Q < 2 * P := hQ2
      _ < 2 * 2 ^ (s + 1) := by omega
      _ = 2 ^ (s + 2) := by ring
  have ha : n.factorization 2 ≤ 2 * s + 2 := by
    by_contra h
    have hb := hcn_newprime_bound (k := s + 2) hn Nat.prime_two hQ hQn rfl (by omega) hQs
    omega
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 5 := ⟨s - 5, by omega⟩
  have hpow := two_mul_add_le_pow t
  refine not_rankRecord_of_C (j := t + 4) hn0 hP Nat.prime_two he ?_ (by omega)
  calc 2 ^ (t + 4) * 2 = 2 ^ (t + 5) := by ring
    _ < P := hsP

end RankRecords
