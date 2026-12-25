module

public import Mathlib
public import HcnRankRecords.RankRecords

@[expose] public section

/-!
# An exact formula for `H`, fast enough for the kernel

`T j n` counts ordered `j`-tuples of positive integers with product `n` (it is `ζ^j`), and
`u k n` counts ordered factorizations of `n` into exactly `k` factors `> 1`. Then
`H n = ∑_k u k n`, `T j n = ∑_i C(j,i) u i n`, and `T j (∏ p^e) = ∏ C(e+j-1, e)`.
`Hc` computes `H` from the exponents alone.
-/

namespace RankRecords
open Finset ArithmeticFunction

/-- Binomial coefficients by a loop (the kernel evaluates this quickly). -/
def chooseL : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => chooseL n k * (n - k) / (k + 1)

theorem chooseL_eq : ∀ n k, chooseL n k = n.choose k
  | n, 0 => by simp [chooseL]
  | n, k + 1 => by
    rw [chooseL, chooseL_eq n k, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos k)

def T : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | j + 1, n => ∑ d ∈ n.divisors, T j d

def u : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.properDivisors, u k d

theorem H_eq_sum_u : ∀ n, 0 < n → ∀ N, Ω n ≤ N → H n = ∑ k ∈ range (N + 1), u k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn N hN
    by_cases h1 : n = 1
    · subst h1
      rw [Finset.sum_range_succ', H_one]
      simp [u, Nat.properDivisors_one]
    · rw [H_eq h1, Finset.sum_range_succ']
      have hu0 : u 0 n = 0 := by simp [u, h1]
      rw [hu0, add_zero]
      simp only [u]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Nat.mem_properDivisors.mp hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 hn
      have hΩ := Ω_lt_of_properDivisor hd
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      exact ih d hd'.2 hd0 M (by omega)

/-- Pascal's rule, summed. -/
theorem pascal_sum (a : ℕ → ℕ) (j : ℕ) :
    ∑ i ∈ range (j + 1), j.choose i * (a i + a (i + 1)) =
      ∑ i ∈ range (j + 2), (j + 1).choose i * a i := by
  rw [Finset.sum_range_succ' (fun i => (j + 1).choose i * a i)]
  simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib, mul_add]
  have h1 : ∑ i ∈ range (j + 1), j.choose i * a i =
      ∑ i ∈ range (j + 1), j.choose (i + 1) * a (i + 1) + a 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => j.choose (i + 1) * a (i + 1))]
    simp [Nat.choose_succ_self]
  rw [h1]
  simp
  ring

theorem T_eq_sum_u : ∀ j n, 0 < n → T j n = ∑ i ∈ range (j + 1), j.choose i * u i n
  | 0, n, _ => by simp [T, u]
  | j + 1, n, hn => by
    rw [T]
    have : ∀ d ∈ n.divisors, T j d = ∑ i ∈ range (j + 1), j.choose i * u i d := fun d hd =>
      T_eq_sum_u j d (Nat.pos_of_mem_divisors hd)
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hs : ∀ i, ∑ d ∈ n.divisors, u i d = u i n + u (i + 1) n := by
      intro i
      rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors, u]
    simp_rw [hs]
    exact pascal_sum (fun i => u i n) j

theorem T_eq_zeta_pow : ∀ j n, T j n = ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n
  | 0, n => by simp [T, ArithmeticFunction.one_apply]
  | j + 1, n => by
    rw [T, pow_succ', zeta_mul_apply]
    exact Finset.sum_congr rfl fun d _ => T_eq_zeta_pow j d

theorem T_prime_pow {p : ℕ} (hp : p.Prime) : ∀ j a, T j (p ^ a) = (a + j - 1).choose a
  | 0, a => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [T]
    · have : p ^ a ≠ 1 := by
        intro h; have := Nat.pow_eq_one.mp h; rcases this with h | h
        · exact hp.one_lt.ne' h
        · omega
      simp only [T, this, if_false]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
  | j + 1, a => by
    rw [T, Nat.sum_divisors_prime_pow hp]
    simp_rw [T_prime_pow hp j]
    rcases j with _ | m
    · simp only [Nat.add_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        exact Nat.choose_eq_zero_of_lt (by omega)
      · intro h; simp at h
    · have : ∀ i, (i + (m + 1) - 1).choose i = (i + m).choose m := fun i => by
        rw [show i + (m + 1) - 1 = i + m by omega, Nat.choose_symm_add]
      simp_rw [this]
      rw [Nat.sum_range_add_choose, show a + (m + 1 + 1) - 1 = a + m + 1 by omega,
        show a + m + 1 = a + (m + 1) by ring, Nat.choose_symm_add]

theorem T_mul_coprime (j : ℕ) {a b : ℕ} (hab : a.Coprime b) : T j (a * b) = T j a * T j b := by
  rw [T_eq_zeta_pow, T_eq_zeta_pow, T_eq_zeta_pow]
  exact (isMultiplicative_zeta.pow).map_mul_of_coprime hab

theorem T_one : ∀ j, T j 1 = 1
  | 0 => by simp [T]
  | j + 1 => by rw [T, Nat.divisors_one, Finset.sum_singleton, T_one j]

/-- The value of a vector of exponents over a list of primes. -/
def valL : List ℕ → List ℕ → ℕ
  | p :: ps, a :: as => p ^ a * valL ps as
  | _, _ => 1

/-- `T j` of the value, from the exponents. -/
def Tv (es : List ℕ) (j : ℕ) : ℕ := (es.map fun a => chooseL (a + j - 1) a).prod

theorem coprime_valL {p : ℕ} (hp : p.Prime) :
    ∀ ps as, (∀ q ∈ ps, q.Prime ∧ q ≠ p) → Nat.Coprime p (valL ps as)
  | p' :: ps, a :: as, h => by
    rw [valL]
    have hq := h p' (by simp)
    exact Nat.Coprime.mul_right ((Nat.coprime_primes hp hq.1).mpr hq.2.symm |>.pow_right a)
      (coprime_valL hp ps as fun q hq' => h q (by simp [hq']))
  | [], _, _ => by simp [valL]
  | _ :: _, [], _ => by simp [valL]

theorem valL_pos : ∀ ps as, (∀ q ∈ ps, q.Prime) → 0 < valL ps as
  | p :: ps, a :: as, h => by
    rw [valL]; exact Nat.mul_pos (pow_pos (h p (by simp)).pos _)
      (valL_pos ps as fun q hq => h q (by simp [hq]))
  | [], _, _ => by simp [valL]
  | _ :: _, [], _ => by simp [valL]

theorem T_valL (j : ℕ) : ∀ ps as, (∀ q ∈ ps, q.Prime) → ps.Nodup → as.length ≤ ps.length →
    T j (valL ps as) = Tv as j
  | p :: ps, a :: as, h, hnd, hlen => by
    have hp := h p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => h q (by simp [hq])
    have hpn : p ∉ ps := (List.nodup_cons.mp hnd).1
    rw [valL, T_mul_coprime j (Nat.Coprime.pow_left a (coprime_valL hp ps as fun q hq =>
      ⟨hps q hq, fun hqp => hpn (hqp ▸ hq)⟩)), T_prime_pow hp,
      T_valL j ps as hps (List.nodup_cons.mp hnd).2 (by simp at hlen; omega)]
    simp [Tv, chooseL_eq]
  | [], [], _, _, _ => by simp [valL, Tv, T_one]
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _ => by simp [valL, Tv, T_one]

theorem Ω_valL : ∀ ps as, (∀ q ∈ ps, q.Prime) → as.length ≤ ps.length → Ω (valL ps as) = as.sum
  | p :: ps, a :: as, h, hlen => by
    have hp := h p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => h q (by simp [hq])
    rw [valL, Ω_mul (pow_ne_zero _ hp.ne_zero) (valL_pos ps as hps).ne',
      Ω_valL ps as hps (by simp at hlen; omega)]
    simp [Ω, hp.primeFactorsList_pow]
  | [], [], _, _ => by simp [valL, Ω]
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, _ => by simp [valL, Ω]

/-- One step of the memo: append `u j` computed from `T j` and the earlier `u i`. -/
def uStep (es : List ℕ) (l : List ℕ) (j : ℕ) : List ℕ :=
  l ++ [Tv es j - ((List.range j).map fun i => chooseL j i * l.getD i 0).sum]

def uList (es : List ℕ) : ℕ → List ℕ
  | 0 => [Tv es 0]
  | j + 1 => uStep es (uList es j) (j + 1)

/-- `H` computed from the exponents. -/
def Hc (es : List ℕ) : ℕ := (uList es es.sum).sum

theorem uList_length (es : List ℕ) : ∀ j, (uList es j).length = j + 1
  | 0 => rfl
  | j + 1 => by simp [uList, uStep, uList_length es j]

theorem uList_spec {n : ℕ} (hn : 0 < n) (es : List ℕ) (hT : ∀ j, Tv es j = T j n) :
    ∀ j, (∀ i, i ≤ j → (uList es j).getD i 0 = u i n) ∧
      (uList es j).sum = ∑ k ∈ range (j + 1), u k n
  | 0 => by
    refine ⟨fun i hi => ?_, ?_⟩
    · have : i = 0 := by omega
      subst this; simp [uList, hT, T, u]
    · simp [uList, hT, T, u]
  | j + 1 => by
    obtain ⟨ih1, ih2⟩ := uList_spec hn es hT j
    have hlen := uList_length es j
    have hlast : Tv es (j + 1) - ((List.range (j + 1)).map fun i =>
        chooseL (j + 1) i * (uList es j).getD i 0).sum = u (j + 1) n := by
      have hs : ((List.range (j + 1)).map fun i => chooseL (j + 1) i * (uList es j).getD i 0).sum
          = ∑ i ∈ range (j + 1), (j + 1).choose i * u i n := by
        rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
        · exact Finset.sum_congr rfl fun i hi => by
            rw [chooseL_eq, ih1 i (by simp at hi; omega)]
      rw [hs, hT, T_eq_sum_u (j + 1) n hn, Finset.sum_range_succ, Nat.choose_self, one_mul]
      omega
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [uList, uStep]
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · rw [List.getD_append _ _ _ _ (by omega)]; exact ih1 i (by omega)
      · have : i = j + 1 := by omega
        subst this
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        simpa using hlast
    · simp only [uList, uStep, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      rw [ih2, hlast, Finset.sum_range_succ (fun k => u k n) (j + 1)]

/-- The exact formula: `H` of a product of distinct primes to powers, from the powers. -/
theorem H_valL (ps as : List ℕ) (h : ∀ q ∈ ps, q.Prime) (hnd : ps.Nodup)
    (hlen : as.length ≤ ps.length) : H (valL ps as) = Hc as := by
  have hn := valL_pos ps as h
  have hT : ∀ j, Tv as j = T j (valL ps as) := fun j => (T_valL j ps as h hnd hlen).symm
  rw [Hc, (uList_spec hn as hT as.sum).2, H_eq_sum_u _ hn as.sum (Ω_valL ps as h hlen).le]

end RankRecords
