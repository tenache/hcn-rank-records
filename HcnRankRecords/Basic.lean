module

public import Mathlib

@[expose] public section

/-!
# Highly composite numbers: definitions and Ramanujan's exponent shape

* `HUN.IsHCN`: highly composite (more divisors than every smaller number);
* `HUN.h`, `HUN.IsHNN`, `HUN.IsHUN`: highly nested (more highly composite divisors than every
  smaller number) and highly useful (both);
* Ramanujan's exponent monotonicity for highly composite numbers, and its consequence that no prime
  is skipped.

Credit: Ramanujan's exponent-shape proof is adapted from work by Tyler Wildberger
and Anugya Sood (Apache-2.0), Palomar entry PALOMAR-2026-12-21-000089; see the note above
`factorization_anti_of_hcn`.
-/

open scoped BigOperators

namespace HUN

noncomputable section

/-! ## Basic arithmetic predicates -/

def divisorCount (n : ℕ) : ℕ := n.divisors.card

def IsHCN (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, m < n → divisorCount m < divisorCount n

noncomputable def hcnDivisors (n : ℕ) : Finset ℕ := by
  classical
  exact n.divisors.filter IsHCN

noncomputable def h (n : ℕ) : ℕ := (hcnDivisors n).card

def IsHNN (n : ℕ) : Prop :=
  ∀ m : ℕ, m < n → h m < h n

def IsHUN (n : ℕ) : Prop := IsHCN n ∧ IsHNN n

/-! ## Prime-exponent profiles and levels -/

/-- The profile has prime support and its exponents are non-increasing
    as the prime increases. This is the exponent-shape conclusion of
    Ramanujan's theorem for HCNs. -/
def RamanujanShape (a : ℕ →₀ ℕ) : Prop :=
  (∀ p ∈ a.support, Nat.Prime p) ∧
  (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≤ q → a q ≤ a p)

/-! Ramanujan's exponent monotonicity. Proof adapted from
    Tyler Wildberger and Anugya Sood, "Erdős Problem 381 (JSP-000315)",
    https://github.com/TWildberger/jsp-000315-erdos381 (commit a601973),
    Erdos381/Basic.lean, `factorization_anti_of_isHighlyComposite`, registered on
    Palomar as PALOMAR-2026-12-21-000089. Licensed under Apache-2.0 (copy in
    third_party/jsp-000315-erdos381/LICENSE). Changes: restated for `divisorCount`
    and `IsHCN`, and adjusted for Lean 4.37.1. -/

lemma divisorCount_eq_prod_of_primeFactors_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) :
    divisorCount n = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [divisorCount, Nat.card_divisors hn]
  refine Finset.prod_subset hS fun p _ hp => ?_
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  simp [hp]

theorem factorization_anti_of_hcn {n p q : ℕ} (hn : IsHCN n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    n.factorization q ≤ n.factorization p := by
  by_contra hlt
  replace hlt : n.factorization p < n.factorization q := Nat.lt_of_not_ge hlt
  have hn0 : n ≠ 0 := hn.1.ne'
  set a := n.factorization p
  set b := n.factorization q
  set d := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hd_le : d ≤ n.factorization q := Nat.sub_le b a
  have hdvd : q ^ d ∣ n := (hq.pow_dvd_iff_le_factorization hn0).mpr hd_le
  let m := (n / q ^ d) * p ^ d
  have hdiv_mul : (n / q ^ d) * q ^ d = n := Nat.div_mul_cancel hdvd
  have hdiv_pos : 0 < n / q ^ d :=
    Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) (pow_pos hq.pos d)
  have hm_pos : 0 < m := mul_pos hdiv_pos (pow_pos hp.pos d)
  have hmn : m < n := by
    have hpow_lt : p ^ d < q ^ d := Nat.pow_lt_pow_left hpq hd_pos.ne'
    calc
      m = (n / q ^ d) * p ^ d := rfl
      _ < (n / q ^ d) * q ^ d := Nat.mul_lt_mul_of_pos_left hpow_lt hdiv_pos
      _ = n := hdiv_mul
  have hσ_eq : divisorCount m = divisorCount n := by
    have hm0 : m ≠ 0 := hm_pos.ne'
    have hdiv0 : n / q ^ d ≠ 0 := hdiv_pos.ne'
    have hpd0 : p ^ d ≠ 0 := (pow_pos hp.pos d).ne'
    have hm_fac : ∀ r, m.factorization r =
        n.factorization r - (q ^ d).factorization r + (p ^ d).factorization r := fun r => by
      simp only [m, Nat.factorization_mul hdiv0 hpd0, Nat.factorization_div hdvd,
        Finsupp.add_apply, Finsupp.tsub_apply]
    have hm_p : m.factorization p = b := by
      rw [hm_fac p, hq.factorization_pow, hp.factorization_pow]
      simp only [Finsupp.single_apply, hpq.ne, hpq.ne', ↓reduceIte]
      omega
    have hm_q : m.factorization q = a := by
      rw [hm_fac q, hq.factorization_pow, hp.factorization_pow]
      simp only [Finsupp.single_apply, hpq.ne, hpq.ne', ↓reduceIte]
      omega
    have hm_other : ∀ r, r ≠ p → r ≠ q → m.factorization r = n.factorization r := by
      intro r hrp hrq
      rw [hm_fac r, hq.factorization_pow, hp.factorization_pow]
      simp only [Finsupp.single_apply, hrq, hrp, hrq.symm, hrp.symm, ↓reduceIte]
      omega
    let S : Finset ℕ := insert p (insert q (n.primeFactors ∪ m.primeFactors))
    have hSn : n.primeFactors ⊆ S :=
      Finset.subset_union_left.trans
        ((Finset.subset_insert q _).trans (Finset.subset_insert p _))
    have hSm : m.primeFactors ⊆ S :=
      Finset.subset_union_right.trans
        ((Finset.subset_insert q _).trans (Finset.subset_insert p _))
    have hpS : p ∈ S := Finset.mem_insert_self p _
    have hqS_erase : q ∈ S.erase p :=
      Finset.mem_erase.mpr ⟨hpq.ne', Finset.mem_insert_of_mem (Finset.mem_insert_self q _)⟩
    rw [divisorCount_eq_prod_of_primeFactors_subset hm0 hSm,
        divisorCount_eq_prod_of_primeFactors_subset hn0 hSn,
        ← Finset.mul_prod_erase S _ hpS,
        ← Finset.mul_prod_erase (S.erase p) _ hqS_erase,
        ← Finset.mul_prod_erase S (fun r => n.factorization r + 1) hpS,
        ← Finset.mul_prod_erase (S.erase p) (fun r => n.factorization r + 1) hqS_erase]
    have hrest :
        ∏ r ∈ (S.erase p).erase q, (m.factorization r + 1) =
          ∏ r ∈ (S.erase p).erase q, (n.factorization r + 1) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
      have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      rw [hm_other r hrp hrq]
    rw [hm_p, hm_q, hrest]
    change (b + 1) * ((a + 1) * _) = (a + 1) * ((b + 1) * _)
    ring
  exact (hn.2 m hmn).ne hσ_eq

theorem ramanujan_shape_of_hcn {n : ℕ} (hn : IsHCN n) :
    RamanujanShape n.factorization := by
  constructor
  · intro p hp
    rw [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors hp
  · intro p q hp hq hpq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact factorization_anti_of_hcn hn hp hq hlt

/-- The no-skipped-prime consequence of exponent monotonicity: every prime
    below a prime divisor of an HCN also divides that HCN. -/
theorem ramanujan_no_skipped_prime {n p q : ℕ}
    (hn : IsHCN n) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≤ q) (hqdiv : q ∣ n) : p ∣ n := by
  have hshape := ramanujan_shape_of_hcn hn
  have hqexp : 1 ≤ n.factorization q :=
    (Nat.Prime.dvd_iff_one_le_factorization hq hn.1.ne').mp hqdiv
  have hpexp : 1 ≤ n.factorization p :=
    le_trans hqexp (hshape.2 p q hp hq hpq)
  exact (Nat.Prime.dvd_iff_one_le_factorization hp hn.1.ne').mpr hpexp

end

end HUN
