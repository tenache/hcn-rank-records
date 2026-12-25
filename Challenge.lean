module

public import Mathlib

/-!
# Highly composite numbers that are records of ordered factorizations

`H n` counts the ordered factorizations of `n` (OEIS A074206): the ways to write `n` as a product
of factors greater than 1, in order. A **rank record** has a larger `H` than every smaller positive
number. A number is **highly composite** when it has more divisors than every smaller number.

1. `hcn_rankRecord_iff`: the numbers that are both are exactly
   1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720.
2. `finalBoss_iff`: start from the highly useful numbers (highly composite, and with more highly
   composite divisors than every smaller number). Each round is the list of record holders for how
   many numbers of the previous round divide a number. The rank records that are on the list in
   every round are exactly 1, 4, 12, 24, 48, 240, 720.

The definitions below are the same as in the library (`HcnRankRecords/`), as Comparator needs.
-/

@[expose] public section

open scoped BigOperators

namespace HUN

noncomputable section

/-- The number of divisors. -/
def divisorCount (n : ℕ) : ℕ := n.divisors.card

/-- Highly composite: more divisors than every smaller number. -/
def IsHCN (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, m < n → divisorCount m < divisorCount n

/-- The highly composite divisors of `n`. -/
noncomputable def hcnDivisors (n : ℕ) : Finset ℕ := by
  classical
  exact n.divisors.filter IsHCN

/-- The number of highly composite divisors of `n`. -/
noncomputable def h (n : ℕ) : ℕ := (hcnDivisors n).card

/-- Highly nested: more highly composite divisors than every smaller number (OEIS A181806). -/
def IsHNN (n : ℕ) : Prop :=
  ∀ m : ℕ, m < n → h m < h n

/-- Highly useful: highly composite and highly nested. -/
def IsHUN (n : ℕ) : Prop := IsHCN n ∧ IsHNN n

end

end HUN

namespace RankRecords

open Finset

/-- Number of ordered factorizations, `H 1 = 1`, `H n = ∑ over proper divisors`. (`H 0 = 0`.) -/
def H : ℕ → ℕ
  | n => if n = 1 then 1 else ∑ x ∈ n.properDivisors.attach, H x.1
decreasing_by exact (Nat.mem_properDivisors.mp x.2).2

/-- A rank record: larger `H` than every smaller positive number. -/
def IsRankRecord (n : ℕ) : Prop := ∀ m, 0 < m → m < n → H m < H n

/-- The eleven numbers. -/
def eleven : Finset ℕ := {1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720}

end RankRecords

namespace FinalBoss

open RankRecords

open Classical in
/-- How many numbers with property `R` divide `n`. -/
noncomputable def count (R : ℕ → Prop) (n : ℕ) : ℕ := (n.divisors.filter R).card

/-- The record holders for `count R`. -/
def records (R : ℕ → Prop) (n : ℕ) : Prop := 0 < n ∧ ∀ m, m < n → count R m < count R n

/-- Round 0: the highly useful numbers. Round `k + 1`: the record holders for how many round-`k`
numbers divide them. -/
def round : ℕ → ℕ → Prop
  | 0 => HUN.IsHUN
  | k + 1 => records (round k)

/-- A final boss: a rank record that stays on the list in every round. -/
def IsFinalBoss (n : ℕ) : Prop := IsRankRecord n ∧ ∀ k, round k n

/-- The seven final bosses. -/
def seven : Finset ℕ := {1, 4, 12, 24, 48, 240, 720}

end FinalBoss

namespace HcnRankRecords

/-- **Theorem.** A number is highly composite and a rank record exactly when it is one of
1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720. -/
theorem hcn_rankRecord_iff (n : ℕ) :
    HUN.IsHCN n ∧ RankRecords.IsRankRecord n ↔ n ∈ RankRecords.eleven := by
  sorry

/-- **Theorem.** The final bosses are exactly 1, 4, 12, 24, 48, 240, 720. -/
theorem finalBoss_iff (n : ℕ) : FinalBoss.IsFinalBoss n ↔ n ∈ FinalBoss.seven := by
  sorry

end HcnRankRecords
