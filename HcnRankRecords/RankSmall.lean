module

public import Mathlib
public import HcnRankRecords.RankFormula

@[expose] public section

/-!
# Helpers for the certificates

Primes below 400 for certificate witnesses, divisor counts from exponent lists, and lemmas about
`List.foldl` with `Option.bind`, used by the search in `RankHand.lean`.
-/

namespace RankRecords
open Finset

/-- The primes below 400, for certificate witnesses. -/
def prc : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]

theorem prc_prime : ∀ q ∈ prc, q.Prime := by
  intro q hq
  simp only [prc, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem prc_nodup : prc.Nodup := by decide

theorem foldl_bind_none {α β : Type} (g : α → β → Option β) :
    ∀ l : List α, l.foldl (fun acc a => acc.bind (g a)) none = none
  | [] => rfl
  | _ :: l => by simp only [List.foldl, Option.bind_none]; exact foldl_bind_none g l

theorem foldl_bind_some {α β : Type} (g : α → β → Option β) :
    ∀ (l : List α) (c0 c1 : β), l.foldl (fun acc a => acc.bind (g a)) (some c0) = some c1 →
      ∀ a ∈ l, ∃ c c', g a c = some c'
  | [], _, _, _, a, ha => by simp at ha
  | x :: l, c0, c1, h, a, ha => by
    simp only [List.foldl, Option.bind_some] at h
    cases hx : g x c0 with
    | none => rw [hx, foldl_bind_none] at h; exact absurd h (by simp)
    | some c0' =>
      rw [hx] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨c0, c0', hx⟩
      · exact foldl_bind_some g l c0' c1 h a ha

theorem getD_range_map (e : ℕ → ℕ) {m k : ℕ} (hk : k < m) :
    ((List.range m).map e).getD k 0 = e k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem T_two {n : ℕ} (hn : 0 < n) : T 2 n = n.divisors.card := by
  have h1 : ∀ d ∈ n.divisors, T 1 d = 1 := by
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    simp only [T]
    rw [Finset.sum_ite_eq' d.divisors 1 (fun _ => 1)]
    simp [hd0.ne']
  rw [show (2 : ℕ) = 1 + 1 from rfl, T, Finset.sum_congr rfl h1, Finset.card_eq_sum_ones]

theorem divisorCount_valL (ps as : List ℕ) (hp : ∀ q ∈ ps, q.Prime) (hnd : ps.Nodup)
    (hlen : as.length ≤ ps.length) : HUN.divisorCount (valL ps as) = Tv as 2 := by
  rw [HUN.divisorCount, ← T_two (valL_pos ps as hp), T_valL 2 ps as hp hnd hlen]

theorem valL_map : ∀ (ps : List ℕ) (f : ℕ → ℕ), valL ps (ps.map f) = (ps.map fun p => p ^ f p).prod
  | [], _ => rfl
  | p :: ps, f => by simp [valL, valL_map ps f]

end RankRecords
