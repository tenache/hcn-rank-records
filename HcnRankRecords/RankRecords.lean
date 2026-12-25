module

public import Mathlib
public import HcnRankRecords.Basic

@[expose] public section

/-!
# Ordered factorizations and rank records

`H n` is the number of ordered factorizations of `n` (OEIS A074206): `H 1 = 1` and
`H n = ∑_{d ∣ n, d < n} H d`. A *rank record* is a number with a larger `H` than every
smaller positive number.

This file has the basic facts about `H` (Lemma A: `H (p m) ≥ 2 H m`), the swap lemmas for highly
composite numbers, a table that computes `H` (proved equal to `H`), and the check that the eleven
numbers are highly composite rank records. The proof is described in `PROOF.md`.
-/

namespace RankRecords

open Finset

/-- Number of ordered factorizations, `H 1 = 1`, `H n = ∑ over proper divisors`. (`H 0 = 0`.) -/
def H : ℕ → ℕ
  | n => if n = 1 then 1 else ∑ x ∈ n.properDivisors.attach, H x.1
decreasing_by exact (Nat.mem_properDivisors.mp x.2).2

theorem H_one : H 1 = 1 := by
  rw [H]; simp

theorem H_eq {n : ℕ} (hn : n ≠ 1) : H n = ∑ d ∈ n.properDivisors, H d := by
  rw [H, if_neg hn]
  exact Finset.sum_attach n.properDivisors H

/-- For `m > 1`, the sum of `H` over all divisors of `m` is `2 H m`. -/
theorem sum_divisors_H {m : ℕ} (hm : 1 < m) : ∑ d ∈ m.divisors, H d = 2 * H m := by
  rw [← Nat.cons_self_properDivisors (by omega), Finset.sum_cons, ← H_eq (by omega)]
  ring

/-- Lemma A: multiplying by any `p ≥ 2` at least doubles `H`, for `m > 1`. -/
theorem lemmaA {p m : ℕ} (hp : 2 ≤ p) (hm : 1 < m) : 2 * H m ≤ H (p * m) := by
  rw [← sum_divisors_H hm, H_eq (by nlinarith)]
  apply Finset.sum_le_sum_of_subset
  intro d hd
  rw [Nat.mem_divisors] at hd
  rw [Nat.mem_properDivisors]
  refine ⟨Dvd.dvd.mul_left hd.1 p, ?_⟩
  have := Nat.le_of_dvd (by omega) hd.1
  nlinarith

theorem lemmaA_pow {m : ℕ} (hm : 1 < m) (s : ℕ) : 2 ^ s * H m ≤ H (2 ^ s * m) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : 1 < 2 ^ s * m := by
      have := Nat.one_le_two_pow (n := s); nlinarith
    have := lemmaA (p := 2) le_rfl h1
    rw [pow_succ, mul_comm (2 ^ s) 2, mul_assoc, mul_assoc]
    calc 2 * (2 ^ s * H m) ≤ 2 * H (2 ^ s * m) := by omega
      _ ≤ H (2 * (2 ^ s * m)) := this

/-- `Ω`, the number of prime factors counted with multiplicity. -/
abbrev Ω (n : ℕ) : ℕ := n.primeFactorsList.length

theorem Ω_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : Ω (a * b) = Ω a + Ω b := by
  simp only [Ω]
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

theorem Ω_pos {k : ℕ} (hk : 1 < k) : 0 < Ω k := by
  simp only [Ω]
  apply List.length_pos_of_ne_nil
  intro h
  rw [Nat.primeFactorsList_eq_nil] at h
  omega

theorem Ω_lt_of_properDivisor {b m : ℕ} (hb : b ∈ m.properDivisors) : Ω b + 1 ≤ Ω m := by
  rw [Nat.mem_properDivisors] at hb
  obtain ⟨⟨k, rfl⟩, hlt⟩ := hb
  have hb0 : b ≠ 0 := by rintro rfl; simp at hlt
  have hk : 1 < k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> simp_all
    · omega
  rw [Ω_mul hb0 (by omega)]
  have := Ω_pos hk
  omega

/-- The divisors of `q * m` for a prime `q` not dividing `m`. -/
theorem sum_divisors_prime_mul {q m : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : m ≠ 0)
    (f : ℕ → ℕ) :
    ∑ d ∈ (q * m).divisors, f d = ∑ b ∈ m.divisors, f b + ∑ b ∈ m.divisors, f (q * b) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hset : (q * m).divisors = m.divisors ∪ m.divisors.image (q * ·) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, -⟩
      by_cases hqd : q ∣ d
      · obtain ⟨b, rfl⟩ := hqd
        exact Or.inr ⟨b, ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp hd, hm⟩, rfl⟩
      · have hc : d.Coprime q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
        exact Or.inl ⟨(Nat.Coprime.dvd_mul_left hc).mp hd, hm⟩
    · rintro (⟨hd, -⟩ | ⟨b, ⟨hb, -⟩, rfl⟩)
      · exact ⟨hd.mul_left q, mul_ne_zero hq0 hm⟩
      · exact ⟨Nat.mul_dvd_mul_left q hb, mul_ne_zero hq0 hm⟩
  have hdisj : Disjoint m.divisors (m.divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    rintro d hd hd'
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hd'
    exact hqm ((dvd_mul_right q b).trans (Nat.mem_divisors.mp hd).1)
  rw [hset, Finset.sum_union hdisj, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.eq_of_mul_eq_mul_left hq.pos hxy

/-- A rank record: larger `H` than every smaller positive number. -/
def IsRankRecord (n : ℕ) : Prop := ∀ m, 0 < m → m < n → H m < H n

/-! ## Swaps inside a highly composite number -/

open HUN in
/-- Every swap in the proof is a case of this: in a highly composite `n = u * v` (coprime),
replacing `u` by a smaller `u'` that is also coprime to `v` gives fewer divisors. -/
theorem hcn_replace {n u v u' : ℕ} (hn : HUN.IsHCN n) (huv : n = u * v)
    (hcop : u.Coprime v) (hcop' : u'.Coprime v) (hlt : u' < u) :
    u'.divisors.card < u.divisors.card := by
  have hv : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; simp at huv; exact absurd huv hn.1.ne'
    · exact h
  have hm : u' * v < n := by rw [huv]; exact Nat.mul_lt_mul_of_pos_right hlt hv
  have := hn.2 (u' * v) hm
  simp only [HUN.divisorCount] at this
  rw [huv, Nat.Coprime.card_divisors_mul hcop', Nat.Coprime.card_divisors_mul hcop] at this
  have hdv : 0 < v.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hv.ne'⟩
  exact Nat.lt_of_mul_lt_mul_right this

theorem card_divisors_prime_pow {p k : ℕ} (hp : p.Prime) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

/-- Upper bound from a new prime: if `p^a ∥ n` (n highly composite), `q'` is a prime not dividing
`n`, `k ≤ a` and `q' < p^k`, then `2 (a - k + 1) < a + 1`. Used as `p^⌊(a+1)/2⌋ < q'`. -/
theorem hcn_newprime_bound {n p q' a k : ℕ} (hn : HUN.IsHCN n) (hp : p.Prime) (hq' : q'.Prime)
    (hq'n : ¬ q' ∣ n) (ha : n.factorization p = a) (hk : k ≤ a) (hlt : q' < p ^ k) :
    2 * (a - k + 1) < a + 1 := by
  have hn0 : n ≠ 0 := hn.1.ne'
  -- n = p^a * v with p ∤ v
  set v := n / p ^ a with hv
  have hpa : p ^ a ∣ n := by rw [← ha]; exact Nat.ordProj_dvd n p
  have hnv : n = p ^ a * v := (Nat.mul_div_cancel' hpa).symm
  have hpv : ¬ p ∣ v := by rw [hv, ← ha]; exact Nat.not_dvd_ordCompl hp hn0
  have hcop : (p ^ a).Coprime v :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpv)
  have hqp : q' ≠ p := by
    rintro rfl
    have : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hlt; have := hq'.two_le; omega
      · exact h
    exact hq'n ((dvd_pow_self q' (by omega : a ≠ 0)).trans hpa)
  have hqv : ¬ q' ∣ v := fun h => hq'n (h.trans ⟨p ^ a, by rw [hnv, mul_comm]⟩)
  have hcop' : (p ^ (a - k) * q').Coprime v := by
    exact Nat.coprime_mul_iff_left.mpr
      ⟨Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpv),
        (Nat.Prime.coprime_iff_not_dvd hq').mpr hqv⟩
  have hlt' : p ^ (a - k) * q' < p ^ a := by
    calc p ^ (a - k) * q' < p ^ (a - k) * p ^ k :=
          Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos _)
      _ = p ^ a := by rw [← pow_add]; congr 1; omega
  have key := hcn_replace hn hnv hcop hcop' hlt'
  have hpq : (p ^ (a - k)).Coprime q' :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hq').mpr (Ne.symm hqp))
  rw [Nat.Coprime.card_divisors_mul hpq, card_divisors_prime_pow hp, card_divisors_prime_pow hp,
    Nat.Prime.divisors hq'] at key
  have : ({1, q'} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hq'.ne_one)
  rw [this] at key
  linarith [key]

theorem card_divisors_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (g : ℕ → ℕ) :
    (∏ p ∈ S, p ^ (g p)).divisors.card = ∏ p ∈ S, (g p + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have haP := hS a (Finset.mem_insert_self a S)
    have hSP : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : (a ^ (g a)).Coprime (∏ p ∈ S, p ^ (g p)) := by
      apply Nat.Coprime.prod_right
      intro p hp
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes haP (hSP p hp)).mpr (fun h => ha (h ▸ hp))
    rw [Nat.Coprime.card_divisors_mul hcop, card_divisors_prime_pow haP, ih hSP]

theorem prod_prime_pow_dvd {n : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ)
    (he : ∀ p ∈ S, n.factorization p = e p) : (∏ p ∈ S, p ^ (e p)) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have haP := hS a (Finset.mem_insert_self a S)
    have hSP : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : (a ^ (e a)).Coprime (∏ p ∈ S, p ^ (e p)) := by
      apply Nat.Coprime.prod_right
      intro p hp
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes haP (hSP p hp)).mpr (fun h => ha (h ▸ hp))
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
    · rw [← he a (Finset.mem_insert_self a S)]; exact Nat.ordProj_dvd n a
    · exact ih hSP (fun p hp => he p (Finset.mem_insert_of_mem hp))

/-- The universal swap, in exponent form. `S` is a finite set of primes (it may contain primes
not dividing `n`, with `e p = 0`), `e` gives `n`'s exponents on `S`. Replacing them by `f`, if
that makes the number smaller, gives fewer divisors. Every swap in the bound scripts is a case. -/
theorem hcn_swap_exponents {n : ℕ} (hn : HUN.IsHCN n) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e f : ℕ → ℕ) (he : ∀ p ∈ S, n.factorization p = e p)
    (hlt : ∏ p ∈ S, p ^ (f p) < ∏ p ∈ S, p ^ (e p)) :
    ∏ p ∈ S, (f p + 1) < ∏ p ∈ S, (e p + 1) := by
  have hn0 : n ≠ 0 := hn.1.ne'
  set u := ∏ p ∈ S, p ^ (e p)
  set v := n / u
  have hu : u ∣ n := prod_prime_pow_dvd S hS e he
  have hnuv : n = u * v := (Nat.mul_div_cancel' hu).symm
  have hpv : ∀ p ∈ S, ¬ p ∣ v := by
    intro p hp hdv
    have h1 : p ^ (e p) ∣ u := Finset.dvd_prod_of_mem (fun p => p ^ (e p)) hp
    have h2 : p ^ (e p) * p ∣ n := by rw [hnuv]; exact Nat.mul_dvd_mul h1 hdv
    rw [← pow_succ, ← he p hp] at h2
    exact Nat.pow_succ_factorization_not_dvd hn0 (hS p hp) h2
  have hcop_of (g : ℕ → ℕ) : (∏ p ∈ S, p ^ (g p)).Coprime v := by
    apply Nat.Coprime.prod_left
    intro p hp
    exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hS p hp)).mpr (hpv p hp))
  have key := hcn_replace hn hnuv (hcop_of e) (hcop_of f) hlt
  rwa [card_divisors_prod_prime_pow S hS, card_divisors_prod_prime_pow S hS] at key

/-! ## Computing `H` with a table, proved equal to `H` -/

/-- One step of the table: `H n` from the values below `n`. -/
def hstep (t : Array ℕ) (n : ℕ) : ℕ :=
  if n = 1 then 1 else ∑ d ∈ Finset.range n, if d ≠ 0 ∧ n % d = 0 then t.getD d 0 else 0

theorem H_zero : H 0 = 0 := by rw [H_eq (by norm_num)]; simp

theorem hstep_eq {t : Array ℕ} {n : ℕ} (ht : ∀ d, d < n → t.getD d 0 = H d) :
    hstep t n = H n := by
  unfold hstep
  by_cases h1 : n = 1
  · rw [if_pos h1, h1, H_one]
  rw [if_neg h1, H_eq h1, ← Finset.sum_filter]
  have hset : (Finset.range n).filter (fun d => d ≠ 0 ∧ n % d = 0) = n.properDivisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_properDivisors]
    constructor
    · rintro ⟨hd, -, hm⟩; exact ⟨Nat.dvd_of_mod_eq_zero hm, hd⟩
    · rintro ⟨hdv, hd⟩
      refine ⟨hd, ?_, Nat.mod_eq_zero_of_dvd hdv⟩
      rintro rfl; rw [zero_dvd_iff] at hdv; omega
  rw [hset]
  exact Finset.sum_congr rfl fun d hd => ht d (Nat.mem_properDivisors.mp hd).2

/-- `H 0, H 1, …, H 720`, written out. `Ht_eq` proves the entries right, checking each against
`hstep` in nine pieces so that no single kernel check is large. -/
def Ht : Array ℕ := #[
  0, 1, 1, 1, 2, 1, 3, 1, 4, 2, 3, 1, 8, 1, 3, 3, 8, 1, 8, 1,
  8, 3, 3, 1, 20, 2, 3, 4, 8, 1, 13, 1, 16, 3, 3, 3, 26, 1, 3, 3,
  20, 1, 13, 1, 8, 8, 3, 1, 48, 2, 8, 3, 8, 1, 20, 3, 20, 3, 3, 1,
  44, 1, 3, 8, 32, 3, 13, 1, 8, 3, 13, 1, 76, 1, 3, 8, 8, 3, 13, 1,
  48, 8, 3, 1, 44, 3, 3, 3, 20, 1, 44, 3, 8, 3, 3, 3, 112, 1, 8, 8,
  26, 1, 13, 1, 20, 13, 3, 1, 76, 1, 13, 3, 48, 1, 13, 3, 8, 8, 3, 3,
  132, 2, 3, 3, 8, 4, 44, 1, 64, 3, 13, 1, 44, 3, 3, 20, 20, 1, 13, 1,
  44, 3, 3, 3, 208, 3, 3, 8, 8, 1, 44, 1, 20, 8, 13, 3, 44, 1, 3, 3,
  112, 3, 48, 1, 8, 13, 3, 1, 132, 2, 13, 8, 8, 1, 13, 8, 48, 3, 3, 1,
  176, 1, 13, 3, 20, 3, 13, 3, 8, 20, 13, 1, 256, 1, 3, 13, 26, 1, 44, 1,
  76, 3, 3, 3, 44, 3, 3, 8, 48, 3, 75, 1, 8, 3, 3, 3, 252, 3, 3, 3,
  44, 3, 13, 1, 112, 26, 3, 1, 44, 1, 13, 13, 20, 1, 44, 3, 8, 3, 13, 1,
  368, 1, 8, 16, 8, 8, 13, 3, 20, 3, 20, 1, 176, 3, 3, 13, 128, 1, 13, 3,
  44, 8, 3, 1, 132, 3, 13, 3, 8, 1, 132, 1, 48, 13, 3, 8, 44, 1, 3, 8,
  132, 1, 13, 1, 8, 13, 13, 3, 544, 2, 13, 3, 8, 1, 44, 3, 20, 20, 3, 3,
  176, 3, 3, 3, 48, 3, 44, 1, 44, 3, 13, 1, 132, 1, 3, 44, 8, 1, 13, 3,
  256, 3, 13, 3, 208, 8, 3, 3, 20, 3, 75, 1, 8, 8, 3, 3, 368, 1, 8, 3,
  44, 3, 44, 4, 20, 13, 3, 1, 44, 1, 44, 20, 112, 1, 13, 3, 8, 13, 3, 1,
  604, 2, 3, 8, 44, 3, 13, 1, 48, 8, 13, 3, 44, 1, 13, 20, 20, 3, 132, 1,
  44, 3, 3, 1, 576, 13, 3, 8, 8, 1, 75, 3, 76, 3, 3, 3, 176, 1, 3, 13,
  208, 1, 13, 3, 8, 48, 13, 3, 132, 1, 13, 3, 8, 3, 44, 3, 112, 3, 13, 1,
  308, 1, 3, 8, 20, 8, 13, 3, 8, 13, 13, 1, 768, 1, 13, 13, 8, 3, 13, 1,
  132, 26, 13, 1, 44, 3, 3, 3, 256, 1, 176, 3, 8, 3, 3, 13, 132, 1, 3, 20,
  44, 1, 75, 1, 48, 13, 3, 1, 176, 3, 13, 3, 20, 3, 13, 8, 44, 8, 3, 1,
  976, 3, 3, 13, 26, 3, 112, 1, 20, 3, 44, 1, 44, 3, 13, 44, 48, 3, 13, 1,
  76, 3, 3, 1, 604, 3, 13, 8, 8, 1, 75, 3, 256, 20, 3, 3, 44, 3, 13, 3,
  132, 1, 44, 1, 8, 44, 3, 3, 368, 2, 13, 8, 44, 3, 13, 3, 20, 3, 3, 8,
  604, 1, 3, 3, 112, 3, 75, 1, 8, 8, 44, 3, 132, 3, 3, 13, 8, 1, 44, 3,
  368, 13, 3, 1, 44, 3, 3, 48, 20, 1, 75, 1, 44, 3, 13, 8, 1376, 1, 8, 3,
  44, 3, 13, 3, 20, 44, 3, 1, 176, 3, 13, 3, 48, 1, 132, 13, 8, 3, 13, 1,
  604, 1, 13, 8, 8, 8, 13, 1, 112, 13, 13, 3, 176, 1, 3, 13, 132, 1, 13, 1,
  44, 20, 3, 3, 368, 8, 3, 13, 8, 3, 308, 1, 20, 3, 3, 3, 44, 8, 13, 8,
  576, 1, 13, 1, 44, 13, 13, 1, 768, 3, 44, 13, 8, 1, 13, 3, 48, 8, 13, 1,
  308, 1, 3, 13, 20, 13, 44, 3, 8, 3, 13, 3, 976, 1, 3, 76, 26, 1, 13, 3,
  132, 3, 13, 1, 176, 3, 20, 3, 48, 3, 75, 1, 8, 44, 3, 3, 132, 3, 3, 3,
  176, 1, 132, 3, 256, 13, 3, 3, 44, 1, 13, 8, 20, 3, 75, 13, 8, 3, 3, 1,
  1888]

/-- Entries `s, …, s + c - 1` of `Ht` satisfy the recursion for `H`. -/
def tabOK (s c : ℕ) : Bool :=
  (List.range' s c).all (fun n => n == 0 || Ht.getD n 0 == hstep Ht n)

theorem tabOK_append {s c₁ c₂ : ℕ} (h₁ : tabOK s c₁ = true) (h₂ : tabOK (s + c₁) c₂ = true) :
    tabOK s (c₁ + c₂) = true := by
  unfold tabOK at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_0 : tabOK 0 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_80 : tabOK 80 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_160 : tabOK 160 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_240 : tabOK 240 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_320 : tabOK 320 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_400 : tabOK 400 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_480 : tabOK 480 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_560 : tabOK 560 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_640 : tabOK 640 81 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tabOK_all : tabOK 0 721 = true := by
  have h : tabOK 0 80 = true := tabOK_0
  have h : tabOK 0 160 = true := tabOK_append h tabOK_80
  have h : tabOK 0 240 = true := tabOK_append h tabOK_160
  have h : tabOK 0 320 = true := tabOK_append h tabOK_240
  have h : tabOK 0 400 = true := tabOK_append h tabOK_320
  have h : tabOK 0 480 = true := tabOK_append h tabOK_400
  have h : tabOK 0 560 = true := tabOK_append h tabOK_480
  have h : tabOK 0 640 = true := tabOK_append h tabOK_560
  have h : tabOK 0 721 = true := tabOK_append h tabOK_640
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ht_eq : ∀ n, n ≤ 720 → Ht.getD n 0 = H n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [H_zero]; rfl
    have hall := tabOK_all
    unfold tabOK at hall
    rw [List.all_eq_true] at hall
    have := hall n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h0 | heq
    · omega
    · rw [heq]; exact hstep_eq fun d hd => ih d hd (by omega)

/-- A Boolean check that `N` is a rank record with `H N = top`. -/
def recOK (N top : ℕ) : Bool :=
  Ht.getD N 0 == top && (Ht.toList.take N).all (fun x => Nat.blt x top)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem isRankRecord_of_recOK {N top : ℕ} (hN : N ≤ 720) (h : recOK N top = true) :
    IsRankRecord N := by
  intro m hm hmN
  unfold recOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨htop, hall⟩ := h
  have hsize : Ht.size = 721 := rfl
  have hmem : Ht.toList[m]'(by simp; omega) ∈ Ht.toList.take N :=
    List.mem_iff_getElem.mpr ⟨m, by simp; omega, by simp⟩
  have hlt := hall _ hmem
  rw [Nat.blt_eq] at hlt
  have hm' : Ht.getD m 0 = Ht.toList[m]'(by simp; omega) := by
    simp [Array.getD_eq_getD_getElem?, hsize, show m < 721 by omega]
  rw [← Ht_eq m (by omega), ← Ht_eq N hN, htop, hm']
  exact hlt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The 11 numbers are rank records (kernel computation). -/
theorem rankRecords_eleven : ∀ n ∈ ({1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720} : Finset ℕ),
    IsRankRecord n := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isRankRecord_of_recOK (top := 1) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 2) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 3) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 8) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 20) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 26) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 48) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 132) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 368) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 604) (by norm_num) (by decide +kernel)
  · exact isRankRecord_of_recOK (top := 1888) (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The 11 numbers are highly composite (kernel computation). -/
theorem hcn_eleven : ∀ n ∈ ({1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720} : Finset ℕ),
    HUN.IsHCN n := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  unfold HUN.IsHCN HUN.divisorCount
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-! ## The eleven numbers -/

/-- The eleven numbers. -/
def eleven : Finset ℕ := {1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720}

end RankRecords
