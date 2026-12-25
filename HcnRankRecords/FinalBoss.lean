module

public import Mathlib
public import HcnRankRecords.RankHandMain

@[expose] public section

/-!
# The final bosses

Start from the highly useful numbers (highly composite and highly nested). Each round is the list of record
holders: the numbers divisible by more numbers of the previous round than any smaller number.
A **final boss** is a rank record that stays on the list in every round.

**Theorem** (`finalBoss_iff`). The final bosses are exactly 1, 4, 12, 24, 48, 240 and 720.

This does not depend on knowing all highly useful numbers: a final boss is highly composite and
a rank record, so it is one of the eleven (`RankHand.classification`), all at most 720, and below
720 every round is computed exactly.
-/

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

def seven : Finset ℕ := {1, 4, 12, 24, 48, 240, 720}

/-! ## Counting with an explicit list -/

/-- How many members of the list `S` divide `m`. -/
def cntS (S : List ℕ) (m : ℕ) : ℕ := (S.filter (fun s => m % s == 0)).length

/-- The record test against a list, for the kernel. -/
def recB (S : List ℕ) (n : ℕ) : Bool :=
  decide (0 < n) && decide (0 < cntS S n) &&
    (List.range n).all (fun m => m == 0 || decide (cntS S m < cntS S n))

theorem count_zero (R : ℕ → Prop) : count R 0 = 0 := by
  classical
  simp [count]

theorem count_eq {R : ℕ → Prop} {S : List ℕ} {N : ℕ} (hnd : S.Nodup) (hpos : ∀ s ∈ S, 0 < s)
    (hR : ∀ d, 0 < d → d ≤ N → (R d ↔ d ∈ S)) {m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    count R m = cntS S m := by
  classical
  unfold count cntS
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, List.mem_toFinset, List.mem_filter,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨hd, -⟩, hRd⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm
    exact ⟨(hR d hd0 ((Nat.le_of_dvd hm hd).trans hmN)).mp hRd, Nat.mod_eq_zero_of_dvd hd⟩
  · rintro ⟨hdS, hdm⟩
    have hd : d ∣ m := Nat.dvd_of_mod_eq_zero hdm
    have hd0 := hpos d hdS
    exact ⟨⟨hd, hm.ne'⟩, (hR d hd0 ((Nat.le_of_dvd hm hd).trans hmN)).mpr hdS⟩

theorem records_iff {R : ℕ → Prop} {S : List ℕ} {N : ℕ} (hnd : S.Nodup) (hpos : ∀ s ∈ S, 0 < s)
    (hR : ∀ d, 0 < d → d ≤ N → (R d ↔ d ∈ S)) {n : ℕ} (hnN : n ≤ N) :
    records R n ↔ recB S n = true := by
  unfold records recB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hn, hlt⟩
    have hcn := count_eq hnd hpos hR hn hnN
    refine ⟨⟨hn, ?_⟩, fun m hm => ?_⟩
    · have := hlt 0 hn; rw [count_zero] at this; omega
    · rcases Nat.eq_zero_or_pos m with h0 | hm0
      · exact Or.inl h0
      · right
        have := hlt m hm
        rwa [count_eq hnd hpos hR hm0 (by omega), hcn] at this
  · rintro ⟨⟨hn, hc⟩, hall⟩
    have hcn := count_eq hnd hpos hR hn hnN
    refine ⟨hn, fun m hm => ?_⟩
    rcases Nat.eq_zero_or_pos m with h0 | hm0
    · subst h0; rw [count_zero, hcn]; exact hc
    · rcases hall m hm with h | h
      · omega
      · rwa [count_eq hnd hpos hR hm0 (by omega), hcn]

/-! ## The rounds below 720 -/

def hcnL : List ℕ := [1, 2, 4, 6, 12, 24, 36, 48, 60, 120, 180, 240, 360, 720]
def U : List ℕ := [1, 2, 4, 12, 24, 48, 120, 240, 360, 720]
def T : List ℕ := [1, 2, 4, 12, 24, 48, 240, 720]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcnL_hcn : ∀ d ∈ hcnL, HUN.IsHCN d := by
  intro d hd
  simp only [hcnL, List.mem_cons, List.not_mem_nil, or_false] at hd
  unfold HUN.IsHCN HUN.divisorCount
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem not_hcn_witness : ∀ d, d ≤ 720 → 0 < d → d ∉ hcnL →
    ∃ w ∈ hcnL, w < d ∧ d.divisors.card ≤ w.divisors.card := by decide +kernel

theorem hcn_iff (d : ℕ) (hd : d ≤ 720) : HUN.IsHCN d ↔ d ∈ hcnL := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨w, -, hwd, hle⟩ := not_hcn_witness d hd h.1 hnot
    have := h.2 w hwd
    unfold HUN.divisorCount at this
    omega
  · exact hcnL_hcn d

theorem h_eq_count (m : ℕ) : HUN.h m = count HUN.IsHCN m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [HUN.h, HUN.hcnDivisors, count]
  unfold HUN.h count
  congr 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem U_check : ∀ n, n ≤ 720 → ((n ∈ hcnL ∧ recB hcnL n = true) ↔ n ∈ U) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T_check_U : ∀ n, n ≤ 720 → (recB U n = true ↔ n ∈ T) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T_check_T : ∀ n, n ≤ 720 → (recB T n = true ↔ n ∈ T) := by decide +kernel

theorem round0 (n : ℕ) (hn : n ≤ 720) : round 0 n ↔ n ∈ U := by
  have hrec : ∀ n, n ≤ 720 → (records HUN.IsHCN n ↔ recB hcnL n = true) := fun n hn =>
    records_iff (by decide) (by decide) (fun d _ hd => hcn_iff d hd) hn
  rw [← U_check n hn]
  simp only [round, HUN.IsHUN, HUN.IsHNN, h_eq_count]
  constructor
  · rintro ⟨hh, hnn⟩
    exact ⟨(hcn_iff n hn).mp hh, (hrec n hn).mp ⟨hh.1, hnn⟩⟩
  · rintro ⟨hmem, hb⟩
    exact ⟨(hcn_iff n hn).mpr hmem, ((hrec n hn).mpr hb).2⟩

theorem round_succ (k : ℕ) : ∀ n, n ≤ 720 → (round (k + 1) n ↔ n ∈ T) := by
  induction k with
  | zero =>
    intro n hn
    rw [← T_check_U n hn]
    exact records_iff (by decide) (by decide) (fun d _ hd => round0 d hd) hn
  | succ k ih =>
    intro n hn
    rw [← T_check_T n hn]
    exact records_iff (by decide) (by decide) (fun d _ hd => ih d hd) hn

/-- **The final bosses** are exactly 1, 4, 12, 24, 48, 240 and 720. -/
theorem finalBoss_iff (n : ℕ) : IsFinalBoss n ↔ n ∈ seven := by
  constructor
  · rintro ⟨hrec, hall⟩
    have h0 := hall 0
    have h11 : n ∈ eleven := (RankHand.classification n).mp ⟨h0.1, hrec⟩
    have hle : n ≤ 720 := by
      simp only [eleven, Finset.mem_insert, Finset.mem_singleton] at h11
      omega
    have hT := (round_succ 0 n hle).mp (hall 1)
    simp only [eleven, Finset.mem_insert, Finset.mem_singleton] at h11
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hT
    simp only [seven, Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro h
    have h11 : n ∈ eleven := by
      simp only [seven, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [eleven, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hle : n ≤ 720 := by
      simp only [seven, Finset.mem_insert, Finset.mem_singleton] at h
      omega
    refine ⟨rankRecords_eleven n h11, fun k => ?_⟩
    rcases k with _ | k
    · rw [round0 n hle]
      simp only [seven, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [U, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [round_succ k n hle]
      simp only [seven, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [T, List.mem_cons, List.not_mem_nil, or_false]
      omega

end FinalBoss

#print axioms FinalBoss.finalBoss_iff
