import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic

/-!
# Unsigned Stirling Numbers of the First Kind, Log-Concavity, and Lemma 2

This file establishes:
1. Positivity of `Nat.stirlingFirst n m` for `1 ≤ m ≤ n`.
2. Log-concavity of `Nat.stirlingFirst N j`:
   `S(N, j - 1) * S(N, j + 1) ≤ S(N, j) ^ 2` for all `N, j ≥ 1`.
3. **Lemma 2** of the paper: for all `2 ≤ m ≤ n`,
   `S(n, m - 1) / S(n, m) ≤ m * (m - 1) / 2`.
4. The exponential generating function in `PowerSeries ℝ`:
   `(PowerSeries.log ℝ) ^ m / m! = ∑_{n ≥ m} (-1)^{n - m} S(n, m) X^n / n!`.
-/

noncomputable section

open scoped Nat
open Nat PowerSeries

namespace Conjecture413

/-- Unsigned Stirling numbers of the first kind are strictly positive for `1 ≤ m ≤ n`. -/
lemma stirlingFirst_pos : ∀ {n m : ℕ}, 1 ≤ m → m ≤ n → 0 < Nat.stirlingFirst n m
  | 0, _, hm, hmn => by omega
  | n + 1, 0, hm, _ => by omega
  | n + 1, 1, _, _ => by
    rw [Nat.stirlingFirst_one_right]
    exact Nat.factorial_pos n
  | n + 1, m + 2, _, hmn => by
    rw [Nat.stirlingFirst_succ_succ]
    have h1 : 0 < Nat.stirlingFirst n (m + 1) := stirlingFirst_pos (by omega) (by omega)
    omega

/-- Log-concavity of unsigned Stirling numbers of the first kind:
`S(N, j - 1) * S(N, j + 1) ≤ S(N, j) ^ 2` for all `N` and `j ≥ 1`.

Proved directly by induction on `N` using the recurrence
`S(N+1, j) = N * S(N, j) + S(N, j - 1)`. -/
theorem stirlingFirst_log_concave (N : ℕ) :
    ∀ j : ℕ, 1 ≤ j →
      Nat.stirlingFirst N (j - 1) * Nat.stirlingFirst N (j + 1) ≤
        (Nat.stirlingFirst N j) ^ 2 := by
  induction N with
  | zero =>
    intro j hj
    have : Nat.stirlingFirst 0 (j + 1) = 0 := Nat.stirlingFirst_zero_succ j
    simp [this]
  | succ N ih =>
    intro j hj
    -- Helper: cross inequality `S(N, j - 2) * S(N, j + 1) ≤ S(N, j - 1) * S(N, j)` for `j ≥ 2`
    have hcross : ∀ r : ℕ,
        Nat.stirlingFirst N r * Nat.stirlingFirst N (r + 3) ≤
          Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 2) := by
      intro r
      have hA := ih (r + 1) (by omega)
      have hB := ih (r + 2) (by omega)
      simp only [Nat.add_sub_cancel] at hA hB
      -- Multiply the two log-concavity inequalities:
      -- `(S r * S (r+2)) * (S (r+1) * S (r+3)) ≤ S (r+1)^2 * S (r+2)^2`
      by_cases hmid : Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 2) = 0
      · rcases Nat.mul_eq_zero.mp hmid with h1 | h2
        · -- `S N (r+1) = 0` implies `N < r + 1` (since `r + 1 ≥ 1`), so `S N (r+3) = 0`
          have hlt : N < r + 1 := by
            by_contra hge
            exact absurd h1 (ne_of_gt (stirlingFirst_pos (by omega) (by omega)))
          rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : N < r + 3), mul_zero]
          exact Nat.zero_le _
        · have hlt : N < r + 2 := by
            by_contra hge
            exact absurd h2 (ne_of_gt (stirlingFirst_pos (by omega) (by omega)))
          rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : N < r + 3), mul_zero]
          exact Nat.zero_le _
      · have hpos : 0 < Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 2) :=
          Nat.pos_of_ne_zero hmid
        have hmul :
            (Nat.stirlingFirst N r * Nat.stirlingFirst N (r + 3)) *
              (Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 2)) ≤
            (Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 2)) *
              (Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 2)) := by
          calc
            (Nat.stirlingFirst N r * Nat.stirlingFirst N (r + 3)) *
                (Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 2))
              = (Nat.stirlingFirst N r * Nat.stirlingFirst N (r + 2)) *
                  (Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 3)) := by ring
            _ ≤ (Nat.stirlingFirst N (r + 1)) ^ 2 * (Nat.stirlingFirst N (r + 2)) ^ 2 :=
                Nat.mul_le_mul hA hB
            _ = (Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 2)) *
                  (Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 2)) := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
    cases j with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- j = 1: LHS has factor S(N+1, 0) = 0
        simp [Nat.stirlingFirst_succ_zero]
      | succ r =>
        -- j = r + 2
        change Nat.stirlingFirst (N + 1) (r + 1) * Nat.stirlingFirst (N + 1) (r + 3) ≤
          (Nat.stirlingFirst (N + 1) (r + 2)) ^ 2
        rw [Nat.stirlingFirst_succ_succ N r,
            Nat.stirlingFirst_succ_succ N (r + 1),
            Nat.stirlingFirst_succ_succ N (r + 2)]
        have h1 : Nat.stirlingFirst N r * Nat.stirlingFirst N (r + 2) ≤
            (Nat.stirlingFirst N (r + 1)) ^ 2 := ih (r + 1) (by omega)
        have h2 : Nat.stirlingFirst N (r + 1) * Nat.stirlingFirst N (r + 3) ≤
            (Nat.stirlingFirst N (r + 2)) ^ 2 := ih (r + 2) (by omega)
        have h3 := hcross r
        have heq1 : r + 1 + 1 = r + 2 := rfl
        have heq2 : r + 2 + 1 = r + 3 := rfl
        rw [heq1, heq2]
        have hN : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
        zify at h1 h2 h3 ⊢
        nlinarith [mul_nonneg (sq_nonneg (N : ℤ)) (sub_nonneg.mpr h2),
          mul_nonneg hN (sub_nonneg.mpr h3)]

/-- Monotonicity of consecutive Stirling ratios in `n` (key step in Lemma 2):
`S(n, m - 1) * S(n - 1, m) ≤ S(n, m) * S(n - 1, m - 1)` for `n > m ≥ 2`. -/
lemma stirlingFirst_ratio_step {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    Nat.stirlingFirst n (m - 1) * Nat.stirlingFirst (n - 1) m ≤
      Nat.stirlingFirst n m * Nat.stirlingFirst (n - 1) (m - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  change Nat.stirlingFirst (N + 1) (r + 1) * Nat.stirlingFirst N (r + 2) ≤
    Nat.stirlingFirst (N + 1) (r + 2) * Nat.stirlingFirst N (r + 1)
  rw [Nat.stirlingFirst_succ_succ N r, Nat.stirlingFirst_succ_succ N (r + 1)]
  have hlc : Nat.stirlingFirst N r * Nat.stirlingFirst N (r + 2) ≤
      (Nat.stirlingFirst N (r + 1)) ^ 2 := stirlingFirst_log_concave N (r + 1) (by omega)
  zify at hlc ⊢
  nlinarith

/-- Natural-number form of Lemma 2:
`2 * S(n, m - 1) ≤ m * (m - 1) * S(n, m)` for all `2 ≤ m ≤ n`. -/
theorem lemma_2_nat {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    2 * Nat.stirlingFirst n (m - 1) ≤ m * (m - 1) * Nat.stirlingFirst n m := by
  induction n, hmn using Nat.le_induction with
  | base =>
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    change 2 * Nat.stirlingFirst (r + 2) (r + 1) ≤
      (r + 2) * (r + 1) * Nat.stirlingFirst (r + 2) (r + 2)
    rw [Nat.stirlingFirst_self, mul_one, Nat.stirlingFirst_succ_self_left, Nat.choose_two_right]
    change 2 * ((r + 2) * (r + 1) / 2) ≤ (r + 2) * (r + 1)
    exact Nat.mul_div_le _ 2
  | succ k hmk ih =>
    have hstep := stirlingFirst_ratio_step hm (by omega : m < k + 1)
    simp only [Nat.add_sub_cancel] at hstep
    have hpos : 0 < Nat.stirlingFirst k m := stirlingFirst_pos (by omega) hmk
    have hmul :
        (2 * Nat.stirlingFirst (k + 1) (m - 1)) * Nat.stirlingFirst k m ≤
          (m * (m - 1) * Nat.stirlingFirst (k + 1) m) * Nat.stirlingFirst k m := by
      calc
        (2 * Nat.stirlingFirst (k + 1) (m - 1)) * Nat.stirlingFirst k m
          = 2 * (Nat.stirlingFirst (k + 1) (m - 1) * Nat.stirlingFirst k m) := by ring
        _ ≤ 2 * (Nat.stirlingFirst (k + 1) m * Nat.stirlingFirst k (m - 1)) :=
            Nat.mul_le_mul_left 2 hstep
        _ = Nat.stirlingFirst (k + 1) m * (2 * Nat.stirlingFirst k (m - 1)) := by ring
        _ ≤ Nat.stirlingFirst (k + 1) m * (m * (m - 1) * Nat.stirlingFirst k m) :=
            Nat.mul_le_mul_left _ ih
        _ = (m * (m - 1) * Nat.stirlingFirst (k + 1) m) * Nat.stirlingFirst k m := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Lemma 2**: For all integers `n ≥ m ≥ 2`,
`S(n, m - 1) / S(n, m) ≤ m * (m - 1) / 2`. -/
theorem lemma_2 {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (Nat.stirlingFirst n (m - 1) : ℝ) / (Nat.stirlingFirst n m : ℝ) ≤
      (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have hpos : (0 : ℝ) < (Nat.stirlingFirst n m : ℝ) :=
    Nat.cast_pos.mpr (stirlingFirst_pos (by omega) hmn)
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  have hnat := lemma_2_nat hm hmn
  have hcast : (2 : ℝ) * (Nat.stirlingFirst n (m - 1) : ℝ) ≤
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Nat.stirlingFirst n m : ℝ) := by
    exact_mod_cast hnat
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hm1] at hcast
  linarith

/-! ## Exponential Generating Function of Unsigned Stirling Numbers -/

/-- The formal power series `∑_{n ≥ m} (-1)^{n - m} S(n, m) X^n / n!`. -/
def stirlingEGF (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    (-1 : ℝ) ^ (n - m) * (Nat.stirlingFirst n m : ℝ) / (n ! : ℝ)

lemma coeff_stirlingEGF (m n : ℕ) :
    coeff n (stirlingEGF m) =
      (-1 : ℝ) ^ (n - m) * (Nat.stirlingFirst n m : ℝ) / (n ! : ℝ) :=
  coeff_mk _ _

lemma stirlingEGF_zero : stirlingEGF 0 = 1 := by
  ext n
  rw [coeff_stirlingEGF, coeff_one]
  cases n with
  | zero => simp
  | succ n => simp [Nat.stirlingFirst_succ_zero]

lemma derivative_stirlingEGF_mul_one_add_X (m : ℕ) :
    d⁄dX (stirlingEGF (m + 1)) * (1 + X) = stirlingEGF m := by
  ext n
  rw [mul_add, mul_one, map_add, coeff_derivative, coeff_stirlingEGF, coeff_stirlingEGF]
  cases n with
  | zero =>
    rw [mul_comm (d⁄dX (stirlingEGF (m + 1))) X, coeff_zero_X_mul, add_zero]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    cases m with
    | zero => simp [Nat.stirlingFirst_self]
    | succ m => simp [Nat.stirlingFirst_zero_succ, Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < m + 2)]
  | succ n =>
    rw [mul_comm (d⁄dX (stirlingEGF (m + 1))) X, coeff_succ_X_mul, coeff_derivative,
      coeff_stirlingEGF]
    by_cases hnm : n + 1 < m
    · have h1 : Nat.stirlingFirst (n + 2) (m + 1) = 0 :=
        Nat.stirlingFirst_eq_zero_of_lt (by omega)
      have h2 : Nat.stirlingFirst (n + 1) (m + 1) = 0 :=
        Nat.stirlingFirst_eq_zero_of_lt (by omega)
      have h3 : Nat.stirlingFirst (n + 1) m = 0 :=
        Nat.stirlingFirst_eq_zero_of_lt (by omega)
      simp [h1, h2, h3]
    · by_cases hnm2 : n + 1 = m
      · subst hnm2
        have h2 : Nat.stirlingFirst (n + 1) (n + 2) = 0 :=
          Nat.stirlingFirst_eq_zero_of_lt (by omega)
        have h1 : Nat.stirlingFirst (n + 2) (n + 2) = 1 := Nat.stirlingFirst_self _
        have h3 : Nat.stirlingFirst (n + 1) (n + 1) = 1 := Nat.stirlingFirst_self _
        rw [h1, h2, h3]
        simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero,
          zero_div]
        rw [Nat.factorial_succ (n + 1)]
        push_cast
        have hfn : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hn2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
        field_simp
        ring
      · -- Here `m < n + 1`, so `m + 1 ≤ n + 1`
        have hsub1 : n + 2 - (m + 1) = (n + 1 - m) := by omega
        have hsub2 : n + 1 - (m + 1) + 1 = n + 1 - m := by omega
        rw [hsub1, ← hsub2, pow_succ]
        have hrec : Nat.stirlingFirst (n + 2) (m + 1) =
            (n + 1) * Nat.stirlingFirst (n + 1) (m + 1) + Nat.stirlingFirst (n + 1) m :=
          Nat.stirlingFirst_succ_succ (n + 1) m
        rw [hrec]
        rw [Nat.factorial_succ (n + 1)]
        push_cast
        have hfn : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hn2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
        field_simp
        ring

/-- Exponential generating function for unsigned Stirling numbers of the first kind:
`(ln(1 + q))^m / m! = ∑_{n ≥ m} (-1)^{n - m} S(n, m) q^n / n!` in `PowerSeries ℝ`. -/
theorem pow_log_div_factorial_eq_stirlingEGF (m : ℕ) :
    ((m ! : ℝ)⁻¹ : ℝ) • (PowerSeries.log ℝ) ^ m = stirlingEGF m := by
  induction m with
  | zero =>
    simp [stirlingEGF_zero]
  | succ m ih =>
    have hunit : IsUnit (1 + X : PowerSeries ℝ) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    refine PowerSeries.derivative.ext ?_ ?_
    · -- Derivatives agree after multiplying by the unit `1 + X`
      apply hunit.mul_right_cancel
      rw [derivative_stirlingEGF_mul_one_add_X]
      have hcast : ((m + 1 : ℕ) : PowerSeries ℝ) = C ((m + 1 : ℕ) : ℝ) := by simp
      have hmul : C (((m + 1)! : ℝ)⁻¹) *
          (((m + 1 : ℕ) : PowerSeries ℝ) * (PowerSeries.log ℝ ^ m * d⁄dX (PowerSeries.log ℝ))) *
          (1 + X) =
        C (((m + 1)! : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ)) * PowerSeries.log ℝ ^ m *
          (d⁄dX (PowerSeries.log ℝ) * (1 + X)) := by
        rw [hcast, map_mul]
        ring
      rw [smul_eq_C_mul, Derivation.leibniz, derivative_C, smul_zero, add_zero,
        smul_eq_mul, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
      rw [hmul, PowerSeries.derivative_log_mul_one_add_X, mul_one, ← ih, smul_eq_C_mul]
      congr 2
      rw [Nat.factorial_succ]
      push_cast
      have h1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    · -- Constant coefficients are both 0
      rw [smul_eq_C_mul, map_mul, constantCoeff_C, map_pow, PowerSeries.constantCoeff_log,
        zero_pow (Nat.succ_ne_zero m), mul_zero, ← coeff_zero_eq_constantCoeff_apply,
        coeff_stirlingEGF, Nat.stirlingFirst_zero_succ]
      simp

end Conjecture413
