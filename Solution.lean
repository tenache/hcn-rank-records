module

public import Mathlib
public import HcnRankRecords.FinalBoss

/-!
# The theorems of `Challenge.lean`, proved
-/

public section

namespace HcnRankRecords

/-- **Theorem.** A number is highly composite and a rank record exactly when it is one of
1, 4, 6, 12, 24, 36, 48, 120, 240, 360, 720. -/
theorem hcn_rankRecord_iff (n : ℕ) :
    HUN.IsHCN n ∧ RankRecords.IsRankRecord n ↔ n ∈ RankRecords.eleven :=
  RankHand.classification n

/-- **Theorem.** The final bosses are exactly 1, 4, 12, 24, 48, 240, 720. -/
theorem finalBoss_iff (n : ℕ) : FinalBoss.IsFinalBoss n ↔ n ∈ FinalBoss.seven :=
  FinalBoss.finalBoss_iff n

end HcnRankRecords

#print axioms HcnRankRecords.hcn_rankRecord_iff
#print axioms HcnRankRecords.finalBoss_iff
