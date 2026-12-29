import Conjecture413.FormalPowerSeries
import Mathlib.Tactic

/-!
# Proof of Theorem 1 (Conjecture 4.1(3) of Goswami, Jha, Kim, and Osburn)

This file completes Section 3 of the paper:
- **Section 3.1**: Strict positivity of all coefficients of `G_k((1 - q) / (1 + q))`.
- **Section 3.2**: Equation (13), pairing of the alternating sum using Lemma 2 and Lemma 3,
  and strict positivity of all coefficients of `G_k(1 / (1 + q))`.
- **Theorem 1**: Both unconditional (for the formal Taylor series `(G_k_exp_neg k).subst t`)
  and directly for the `q`-hypergeometric series `Gk_subst k ((1 - q)/(1 + q))` and
  `Gk_subst k (1 / (1 + q))` given the cited Mellin-transform Taylor identity from [2].
-/

noncomputable section

open scoped Nat BigOperators
open Finset PowerSeries

namespace Conjecture413

/-! ## Section 3.1: Positivity of `G_k((1 - q) / (1 + q))` -/

/-- Section 3.1: Every coefficient of `G_k(e^{-t})` substituted with `t = ln((1+q)/(1-q))`
is strictly positive for all `k ≥ 1`. -/
theorem coeff_Gk_one_sub_div_one_add_pos {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    0 < coeff m ((G_k_exp_neg k).subst t_sub2) := by
  rw [coeff_subst_eq_sum constantCoeff_t_sub2]
  have hmem : m ∈ range (m + 1) := mem_range.mpr (Nat.lt_succ_self m)
  have hnonneg : ∀ d ∈ range (m + 1),
      0 ≤ coeff d (G_k_exp_neg k) * coeff m (t_sub2 ^ d) := by
    intro d _
    have hB : 0 < coeff d (G_k_exp_neg k) := by
      rw [G_k_exp_neg, coeff_mk]
      exact div_pos (B_pos hk d) (Nat.cast_pos.mpr (Nat.factorial_pos d))
    have ht : 0 ≤ coeff m (t_sub2 ^ d) := coeff_pow_nonneg coeff_t_sub2_nonneg d m
    exact mul_nonneg (le_of_lt hB) ht
  have hlast : 0 < coeff m (G_k_exp_neg k) * coeff m (t_sub2 ^ m) := by
    rw [G_k_exp_neg, coeff_mk, coeff_pow_self_of_constantCoeff_zero constantCoeff_t_sub2,
      coeff_one_t_sub2]
    have hB := B_pos hk m
    have hfac : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  exact lt_of_lt_of_le hlast (Finset.single_le_sum hnonneg hmem)

/-! ## Section 3.2: Equation (13) and Positivity of `G_k(1 / (1 + q))` -/

/-- **Equation (13)**: For all `k ≥ 1` and `n ≥ 1`,
`[q^n] G_k(1 / (1 + q)) = (1 / n!) * ∑_{m=1}^n (-1)^{n - m} S(n, m) B_m`. -/
theorem coeff_Gk_inv_one_add_eq (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    coeff n ((G_k_exp_neg k).subst t_sub1) =
      (1 / (n ! : ℝ)) *
        ∑ m ∈ Icc 1 n, (-1 : ℝ) ^ (n - m) * (Nat.stirlingFirst n m : ℝ) * B k m := by
  rw [coeff_subst_eq_sum constantCoeff_t_sub1]
  have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
    ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp : (0 : ℕ) ∉ Icc 1 n)]
  have h0 : coeff 0 (G_k_exp_neg k) * coeff n (t_sub1 ^ 0) = 0 := by
    rw [pow_zero, coeff_one]
    have : n ≠ 0 := by omega
    simp [this]
  rw [h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [G_k_exp_neg, coeff_mk, t_sub1]
  have hegf := congrArg (coeff n) (pow_log_div_factorial_eq_stirlingEGF m)
  rw [map_smul, smul_eq_mul, coeff_stirlingEGF] at hegf
  have hterm : B k m / (m ! : ℝ) * coeff n (PowerSeries.log ℝ ^ m) =
      B k m * ((m ! : ℝ)⁻¹ * coeff n (PowerSeries.log ℝ ^ m)) := by ring
  rw [hterm, hegf]
  ring

/-- Pairing lemma for strictly increasing alternating sums:
if `a 1 > 0` and `a (m - 1) < a m` for all `2 ≤ m ≤ n`, then
`∑_{m=1}^n (-1)^{n - m} a m > 0`. -/
lemma alternating_sum_pos_of_strictMono {a : ℕ → ℝ} :
    ∀ {n : ℕ}, 1 ≤ n → 0 < a 1 → (∀ m, 2 ≤ m → m ≤ n → a (m - 1) < a m) →
      0 < ∑ m ∈ Icc 1 n, (-1 : ℝ) ^ (n - m) * a m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn ha1 hmono
    match n with
    | 0 => omega
    | 1 =>
      simp [ha1]
    | 2 =>
      have hIcc : Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      have h12 : a 1 < a 2 := hmono 2 (by omega) (by omega)
      norm_num
      linarith
    | n' + 3 =>
      have hIcc : Icc 1 (n' + 3) = insert (n' + 3) (insert (n' + 2) (Icc 1 (n' + 1))) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have htail :
          ∑ m ∈ Icc 1 (n' + 1), (-1 : ℝ) ^ (n' + 3 - m) * a m =
          ∑ m ∈ Icc 1 (n' + 1), (-1 : ℝ) ^ (n' + 1 - m) * a m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmle : m ≤ n' + 1 := (mem_Icc.mp hm).2
        have hexp : n' + 3 - m = (n' + 1 - m) + 2 := by omega
        rw [hexp, pow_add]
        ring
      rw [htail]
      have hrec : 0 < ∑ m ∈ Icc 1 (n' + 1), (-1 : ℝ) ^ (n' + 1 - m) * a m :=
        ih (n' + 1) (by omega) (by omega) ha1 fun m hm1 hm2 => hmono m hm1 (by omega)
      have hpair : a (n' + 2) < a (n' + 3) := hmono (n' + 3) (by omega) (by omega)
      have hsub1 : n' + 3 - (n' + 3) = 0 := by omega
      have hsub2 : n' + 3 - (n' + 2) = 1 := by omega
      rw [hsub1, hsub2]
      norm_num
      linarith

/-- Combining Lemmas 2 and 3: for all `k ≥ 1` and `2 ≤ m ≤ n`,
`S(n, m - 1) * B_{m - 1} < S(n, m) * B_m`. -/
theorem stirling_mul_B_strictMono {k n m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (Nat.stirlingFirst n (m - 1) : ℝ) * B k (m - 1) <
      (Nat.stirlingFirst n m : ℝ) * B k m := by
  have hL2 := lemma_2 hm hmn
  have hL3 := lemma_3 hk hm
  have hSnm_pos : (0 : ℝ) < (Nat.stirlingFirst n m : ℝ) :=
    Nat.cast_pos.mpr (stirlingFirst_pos (by omega) hmn)
  have hBm1_pos : 0 < B k (m - 1) := B_pos hk (m - 1)
  have h1 : (Nat.stirlingFirst n (m - 1) : ℝ) ≤
      ((m : ℝ) * ((m : ℝ) - 1) / 2) * (Nat.stirlingFirst n m : ℝ) :=
    (div_le_iff₀ hSnm_pos).mp hL2
  have h2 : ((m : ℝ) * ((m : ℝ) - 1) / 2) * B k (m - 1) < B k m :=
    (lt_div_iff₀ hBm1_pos).mp hL3
  calc
    (Nat.stirlingFirst n (m - 1) : ℝ) * B k (m - 1)
      ≤ (((m : ℝ) * ((m : ℝ) - 1) / 2) * (Nat.stirlingFirst n m : ℝ)) * B k (m - 1) := by gcongr
    _ = (Nat.stirlingFirst n m : ℝ) * (((m : ℝ) * ((m : ℝ) - 1) / 2) * B k (m - 1)) := by ring
    _ < (Nat.stirlingFirst n m : ℝ) * B k m := by gcongr

/-- Section 3.2: Every coefficient of `G_k(e^{-t})` substituted with `t = ln(1 + q)`
is strictly positive for all `k ≥ 1`. -/
theorem coeff_Gk_inv_one_add_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 < coeff n ((G_k_exp_neg k).subst t_sub1) := by
  cases n with
  | zero =>
    rw [coeff_subst_eq_sum constantCoeff_t_sub1]
    simp [G_k_exp_neg, B_zero hk]
  | succ n' =>
    rw [coeff_Gk_inv_one_add_eq k (Nat.succ_pos n')]
    apply mul_pos (by positivity)
    simp_rw [mul_assoc]
    refine alternating_sum_pos_of_strictMono
      (a := fun m => (Nat.stirlingFirst (n' + 1) m : ℝ) * B k m)
      (Nat.succ_pos n') ?_ ?_
    · have hS : (0 : ℝ) < (Nat.stirlingFirst (n' + 1) 1 : ℝ) :=
        Nat.cast_pos.mpr (stirlingFirst_pos (by omega) (by omega))
      exact mul_pos hS (B_pos hk 1)
    · intro m hm1 hm2
      exact stirling_mul_B_strictMono hk hm1 hm2

/-! ## Theorem 1 (Conjecture 4.1(3) of Goswami, Jha, Kim, and Osburn) -/

/-- **Theorem 1 (Unconditional Taylor-series form)**:
For every integer `k ≥ 1`, all coefficients of the formal power series obtained by
substituting `t = ln(1 + q)` (i.e. `e^{-t} = 1 / (1 + q)`) and `t = ln((1+q)/(1-q))`
(i.e. `e^{-t} = (1 - q) / (1 + q)`) into `G_k(e^{-t}) = ∑ (B_n / n!) t^n` are strictly positive. -/
theorem theorem_1_taylor {k : ℕ} (hk : 1 ≤ k) :
    (∀ n : ℕ, 0 < coeff n ((G_k_exp_neg k).subst t_sub1)) ∧
    (∀ n : ℕ, 0 < coeff n ((G_k_exp_neg k).subst t_sub2)) :=
  ⟨coeff_Gk_inv_one_add_pos hk, coeff_Gk_one_sub_div_one_add_pos hk⟩

/-- **Theorem 1 (Conjecture 4.1(3) of [2], full `q`-hypergeometric form)**:
Assuming the cited Mellin-transform Taylor expansion from Goswami, Jha, Kim, and Osburn
[2, Section 2, Equations (2.4), (2.5), (2.20)] (`hGJKO : Gk_subst k q_exp_neg = G_k_exp_neg k`),
for every integer `k ≥ 1`, all coefficients of the formal power series
`G_k(1 / (1 + q))` and `G_k((1 - q) / (1 + q))` are strictly positive. -/
theorem theorem_1 {k : ℕ} (hk : 1 ≤ k)
    (hGJKO : Gk_subst k q_exp_neg = G_k_exp_neg k) :
    (∀ n : ℕ, 0 < coeff n (Gk_subst k q_inv_one_add)) ∧
    (∀ n : ℕ, 0 < coeff n (Gk_subst k q_one_sub_div_one_add)) := by
  have h1 : Gk_subst k q_inv_one_add = (G_k_exp_neg k).subst t_sub1 := by
    rw [← q_exp_neg_subst_t_sub1, ← Gk_subst_comp k constantCoeff_q_exp_neg constantCoeff_t_sub1,
      hGJKO]
  have h2 : Gk_subst k q_one_sub_div_one_add = (G_k_exp_neg k).subst t_sub2 := by
    rw [← q_exp_neg_subst_t_sub2, ← Gk_subst_comp k constantCoeff_q_exp_neg constantCoeff_t_sub2,
      hGJKO]
  rw [h1, h2]
  exact theorem_1_taylor hk

end Conjecture413
