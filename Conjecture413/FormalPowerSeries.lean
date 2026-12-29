import Conjecture413.Stirling
import Conjecture413.GrowthBound
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-!
# Formal Power Series Identities and the Habiro-Type Series `G_k(q)`

This file formalizes:
1. General `PowerSeries ℝ` helpers for substitution at series with zero constant term.
2. The formal power series `G_k_exp_neg k` and `C_series k` (Equation (4)), and the
   exact equivalence between Equation (4) and Equation (5).
3. The two substitution series:
   - `t_sub1 = ln(1 + q)` with `e^{-t_sub1} = 1 / (1 + q)`
   - `t_sub2 = ln((1 + q)/(1 - q)) = 2 ∑_{j ≥ 0} q^{2j+1}/(2j+1)` with `e^{-t_sub2} = (1 - q)/(1 + q)`
4. The `q`-hypergeometric definition (Equation (1)) of `G_k(q(x))` for any formal power series
   `q(x)` with `constantCoeff q = 1`, proving well-definedness (Section 2, paragraph 1) and
   functoriality `(Gk_subst k q).subst t = Gk_subst k (q.subst t)`.
-/

noncomputable section

open scoped Nat BigOperators
open Finset PowerSeries

namespace Conjecture413

/-! ## General `PowerSeries ℝ` helpers -/

/-- If `constantCoeff b = 0`, then `coeff e (b ^ d) = 0` whenever `e < d`. -/
lemma coeff_pow_eq_zero_of_lt {b : PowerSeries ℝ} (hb : constantCoeff b = 0) :
    ∀ {d e : ℕ}, e < d → coeff e (b ^ d) = 0
  | 0, _, h => by omega
  | d + 1, e, h => by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_zero_eq_constantCoeff, hb, zero_mul]
    · have hp2 : p.2 < d := by omega
      rw [coeff_pow_eq_zero_of_lt hb hp2, mul_zero]

/-- If `constantCoeff b = 0`, then `coeff n (f.subst b) = ∑ d ∈ range (n + 1), coeff d f * coeff n (b ^ d)`. -/
lemma coeff_subst_eq_sum {b : PowerSeries ℝ} (hb : constantCoeff b = 0)
    (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (f.subst b) = ∑ d ∈ range (n + 1), coeff d f * coeff n (b ^ d) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hb)]
  rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · rfl
  · intro d hd
    simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hlt : n < d := by omega
    rw [coeff_pow_eq_zero_of_lt hb hlt, mul_zero] at hd
    exact hd rfl

/-- If `constantCoeff b = 0`, then `coeff d (b ^ d) = (coeff 1 b) ^ d`. -/
lemma coeff_pow_self_of_constantCoeff_zero {b : PowerSeries ℝ} (hb : constantCoeff b = 0) :
    ∀ d : ℕ, coeff d (b ^ d) = (coeff 1 b) ^ d
  | 0 => by simp
  | d + 1 => by
    rw [pow_succ', coeff_mul, pow_succ']
    have hmem : (1, d) ∈ Finset.antidiagonal (d + 1) := by
      simp [Finset.mem_antidiagonal, add_comm]
    rw [Finset.sum_eq_single (1, d)]
    · rw [coeff_pow_self_of_constantCoeff_zero hb d]
    · intro p hp hne
      have hsum : p.1 + p.2 = d + 1 := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, coeff_zero_eq_constantCoeff, hb, zero_mul]
      · have hp2 : p.2 < d := by
          have : p.1 ≠ 1 := by
            intro h1
            apply hne
            ext
            · exact h1
            · omega
          omega
        rw [coeff_pow_eq_zero_of_lt hb hp2, mul_zero]
    · intro hnot; exact absurd hmem hnot

/-- Nonnegative coefficients are preserved under multiplication. -/
lemma coeff_mul_nonneg {f g : PowerSeries ℝ}
    (hf : ∀ i, 0 ≤ coeff i f) (hg : ∀ i, 0 ≤ coeff i g) (n : ℕ) :
    0 ≤ coeff n (f * g) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

/-- Nonnegative coefficients are preserved under powers. -/
lemma coeff_pow_nonneg {b : PowerSeries ℝ} (hb : ∀ i, 0 ≤ coeff i b) :
    ∀ d n : ℕ, 0 ≤ coeff n (b ^ d)
  | 0, n => by
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | d + 1, n => by
    rw [pow_succ']
    exact coeff_mul_nonneg hb (coeff_pow_nonneg hb d) n

/-! ## Equation (4) and Equation (5) in `PowerSeries ℝ` -/

/-- Formal Taylor series `G_k(e^{-t}) = ∑_{n ≥ 0} (B_n / n!) t^n` (Equation (4)). -/
def G_k_exp_neg (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => B k n / (n ! : ℝ)

/-- Formal series `∑_{n ≥ 0} (C_n / n!) (t / (2k + 1))^n` (Equation (4)). -/
def C_series (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => C k n / ((n ! : ℝ) * (2 * k + 1 : ℝ) ^ n)

/-- Equation (4) from Equation (5):
`G_k(e^{-t}) = e^{(k^2 / (2k+1)) t} * ∑ (C_n / n!) (t / (2k+1))^n`. -/
theorem G_k_exp_neg_eq_exp_mul_C_series (k : ℕ) :
    G_k_exp_neg k =
      PowerSeries.rescale ((k : ℝ) ^ 2 / (2 * k + 1 : ℝ)) (PowerSeries.exp ℝ) * C_series k := by
  ext n
  rw [G_k_exp_neg, coeff_mk, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (PowerSeries.rescale ((k : ℝ) ^ 2 / (2 * k + 1 : ℝ)) (PowerSeries.exp ℝ)) *
      coeff j (C_series k))]
  rw [← Finset.sum_range_reflect]
  unfold B
  have hfac_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := ne_of_gt (two_k_add_one_pos k)
  rw [one_div, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + 1 - 1 - j = n - j := by omega
  have hsub2 : n - (n - j) = j := Nat.sub_sub_self hjn
  rw [hsub, hsub2]
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, C_series, coeff_mk,
    eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  have hch : (Nat.choose n j : ℝ) * ((j ! : ℝ) * ((n - j)! : ℝ)) = (n ! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial hjn
    have hcast : (Nat.choose n j : ℝ) * (j ! : ℝ) * ((n - j)! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast this
    linarith
  have hpow : (2 * k + 1 : ℝ) ^ n = (2 * k + 1 : ℝ) ^ (n - j) * (2 * k + 1 : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  have hkj : ((k : ℝ) ^ 2) ^ (n - j) = (k : ℝ) ^ (2 * (n - j)) := by
    rw [← pow_mul]
  have hfj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfnj : ((n - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  rw [div_pow, hkj, hpow]
  field_simp [hfac_n, h2k1, hfj, hfnj]
  linear_combination C k j * (k : ℝ) ^ (2 * (n - j)) * hch

/-- Equation (4) in exact paper form:
`e^{-(k^2 / (2k+1)) t} * G_k(e^{-t}) = ∑ (C_n / n!) (t / (2k+1))^n`. -/
theorem exp_neg_mul_G_k_exp_neg (k : ℕ) :
    PowerSeries.rescale (-((k : ℝ) ^ 2 / (2 * k + 1 : ℝ))) (PowerSeries.exp ℝ) *
      G_k_exp_neg k = C_series k := by
  rw [G_k_exp_neg_eq_exp_mul_C_series, ← mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add]
  simp

/-! ## The Two Rational Substitutions `e^{-t} = 1 / (1 + q)` and `e^{-t} = (1 - q) / (1 + q)` -/

lemma subst_one' {t : PowerSeries ℝ} (ht : HasSubst t) :
    (1 : PowerSeries ℝ).subst t = 1 := by
  rw [← PowerSeries.coe_substAlgHom ht, map_one]

/-- `q_exp_neg = e^{-t}` as a formal power series. -/
def q_exp_neg : PowerSeries ℝ :=
  PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)

lemma constantCoeff_q_exp_neg : constantCoeff q_exp_neg = 1 := by
  rw [q_exp_neg, ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  simp

/-- `q_inv_one_add = 1 / (1 + q) = ∑_{n ≥ 0} (-1)^n q^n`. -/
def q_inv_one_add : PowerSeries ℝ :=
  PowerSeries.mk fun n => (-1 : ℝ) ^ n

lemma q_inv_one_add_mul : q_inv_one_add * (1 + X) = 1 :=
  PowerSeries.mk_neg_one_pow_mul_one_add_eq_one ℝ

lemma constantCoeff_q_inv_one_add : constantCoeff q_inv_one_add = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, q_inv_one_add, coeff_mk, pow_zero]

/-- `q_one_sub_div_one_add = (1 - q) / (1 + q)`. -/
def q_one_sub_div_one_add : PowerSeries ℝ :=
  (1 - X) * q_inv_one_add

lemma q_one_sub_div_one_add_mul : q_one_sub_div_one_add * (1 + X) = 1 - X := by
  rw [q_one_sub_div_one_add, mul_assoc, q_inv_one_add_mul, mul_one]

lemma constantCoeff_q_one_sub_div_one_add : constantCoeff q_one_sub_div_one_add = 1 := by
  rw [q_one_sub_div_one_add, map_mul, map_sub, map_one, constantCoeff_X, sub_zero,
    constantCoeff_q_inv_one_add, mul_one]

/-- First substitution: `t_sub1 = ln(1 + q)`. -/
def t_sub1 : PowerSeries ℝ := PowerSeries.log ℝ

lemma constantCoeff_t_sub1 : constantCoeff t_sub1 = 0 :=
  PowerSeries.constantCoeff_log

/-- Formal identity `e^{-ln(1 + q)} = 1 / (1 + q)`. -/
theorem q_exp_neg_subst_t_sub1 : q_exp_neg.subst t_sub1 = q_inv_one_add := by
  have ht : HasSubst t_sub1 := HasSubst.of_constantCoeff_zero' constantCoeff_t_sub1
  have hunit : IsUnit (1 + X : PowerSeries ℝ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  apply hunit.mul_right_cancel
  rw [q_inv_one_add_mul]
  have hexp : (PowerSeries.exp ℝ).subst t_sub1 = 1 + X := PowerSeries.subst_exp_log ℝ
  rw [← hexp, ← PowerSeries.subst_mul ht]
  have hprod : q_exp_neg * PowerSeries.exp ℝ = 1 := by
    have h1 : PowerSeries.exp ℝ = PowerSeries.rescale (1 : ℝ) (PowerSeries.exp ℝ) := by simp
    conv_lhs => rhs; rw [h1]
    rw [q_exp_neg, PowerSeries.exp_mul_exp_eq_exp_add]
    simp
  rw [hprod]
  exact subst_one' ht

/-- Second substitution: `t_sub2 = ln((1 + q) / (1 - q)) = 2 ∑_{j ≥ 0} q^{2j+1} / (2j + 1)`. -/
def t_sub2 : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n % 2 = 1 then 2 / (n : ℝ) else 0

lemma constantCoeff_t_sub2 : constantCoeff t_sub2 = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, t_sub2, coeff_mk]
  simp

lemma coeff_t_sub2_nonneg (n : ℕ) : 0 ≤ coeff n t_sub2 := by
  rw [t_sub2, coeff_mk]
  split_ifs
  · positivity
  · norm_num

lemma coeff_one_t_sub2 : coeff 1 t_sub2 = 2 := by
  rw [t_sub2, coeff_mk]
  norm_num

/-- `t_sub2 = ln(1 + q) - ln(1 - q)`. -/
theorem t_sub2_eq_log_sub :
    t_sub2 = PowerSeries.log ℝ - PowerSeries.rescale (-1 : ℝ) (PowerSeries.log ℝ) := by
  ext n
  rw [t_sub2, coeff_mk, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_log]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_natCast]
    have hneg : (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℝ)) =
        -1 / ((n + 1 : ℕ) : ℝ) := by
      have hodd : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1 + 1) = -1 := by
        rw [← pow_add, show (n + 1) + (n + 1 + 1) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      calc
        (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℝ))
          = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1 + 1)) / ((n + 1 : ℕ) : ℝ) := by ring
        _ = -1 / ((n + 1 : ℕ) : ℝ) := by rw [hodd]
    rw [hneg]
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with hev | hodd
    · rw [hev]
      simp only [zero_ne_one, ↓reduceIte]
      have hsign : (-1 : ℝ) ^ (n + 1 + 1) = -1 := by
        obtain ⟨m, hm⟩ : ∃ m, n + 1 = 2 * m := ⟨(n + 1) / 2, by omega⟩
        rw [hm, pow_succ, pow_mul]; norm_num
      rw [hsign]; ring
    · rw [hodd]
      simp only [↓reduceIte]
      have hsign : (-1 : ℝ) ^ (n + 1 + 1) = 1 := by
        obtain ⟨m, hm⟩ : ∃ m, n + 1 = 2 * m + 1 := ⟨(n + 1) / 2, by omega⟩
        rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
      rw [hsign]; ring

/-- Formal identity `e^{-t_sub2} = (1 - q) / (1 + q)`. -/
theorem q_exp_neg_subst_t_sub2 : q_exp_neg.subst t_sub2 = q_one_sub_div_one_add := by
  have ht2 : HasSubst t_sub2 := HasSubst.of_constantCoeff_zero' constantCoeff_t_sub2
  have hunit : IsUnit (1 + X : PowerSeries ℝ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  apply hunit.mul_right_cancel
  rw [q_one_sub_div_one_add_mul]
  -- Show `d⁄dX (q_exp_neg.subst t_sub2 * (1 + X))` or use `exp(log(1-X) - log(1+X))`
  -- Compute via `exp(-t_sub2) * (1 + X) = (exp(-log(1+X)) * exp(log(1-X))) * (1 + X)`
  have hneg_t2 : (-t_sub2 : PowerSeries ℝ) =
      PowerSeries.rescale (-1 : ℝ) (PowerSeries.log ℝ) - PowerSeries.log ℝ := by
    rw [t_sub2_eq_log_sub]; ring
  have hlog_neg_const : constantCoeff (PowerSeries.rescale (-1 : ℝ) (PowerSeries.log ℝ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_log]
    simp
  have hlog_neg_subst : HasSubst (PowerSeries.rescale (-1 : ℝ) (PowerSeries.log ℝ)) :=
    HasSubst.of_constantCoeff_zero' hlog_neg_const
  -- Show `q_exp_neg.subst t_sub2 = (exp ℝ).subst (-t_sub2)`
  have hq_sub : q_exp_neg.subst t_sub2 = (PowerSeries.exp ℝ).subst (-t_sub2) := by
    rw [q_exp_neg, PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (HasSubst.smul_X' (-1 : ℝ)) ht2]
    congr 1
    rw [PowerSeries.subst_smul ht2, PowerSeries.subst_X ht2, neg_one_smul]
  rw [hq_sub]
  have hderiv_t2 : d⁄dX t_sub2 * ((1 + X) * (1 - X)) = 2 := by
    have h1 : d⁄dX (PowerSeries.rescale (-1 : ℝ) (PowerSeries.log ℝ)) * (1 - X) = -1 := by
      ext n
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_rescale,
        PowerSeries.coeff_log]
      simp only [Nat.succ_ne_zero, ↓reduceIte, eq_ratCast, Rat.cast_div, Rat.cast_pow,
        Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
      cases n with
      | zero =>
        rw [mul_comm _ X, PowerSeries.coeff_zero_X_mul, sub_zero, map_neg, coeff_one]
        norm_num
      | succ n =>
        rw [mul_comm _ X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.coeff_rescale, PowerSeries.coeff_log]
        simp only [Nat.succ_ne_zero, ↓reduceIte, eq_ratCast, Rat.cast_div, Rat.cast_pow,
          Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
        have hpos1 : ((n + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hpos2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hpow1 : (-1 : ℝ) ^ (n + 1 + 1) * (-1 : ℝ) ^ (n + 1 + 1 + 1) = -1 := by
          rw [← pow_add, show (n + 1 + 1) + (n + 1 + 1 + 1) = 2 * (n + 2) + 1 by omega,
            pow_succ, pow_mul]; norm_num
        have hpow2 : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1 + 1) = -1 := by
          rw [← pow_add, show (n + 1) + (n + 1 + 1) = 2 * (n + 1) + 1 by omega,
            pow_succ, pow_mul]; norm_num
        rw [map_neg, coeff_one]
        simp only [Nat.succ_ne_zero, ↓reduceIte, neg_zero]
        field_simp [hpos1, hpos2]
        push_cast
        ring
    rw [t_sub2_eq_log_sub, map_sub, sub_mul]
    have ha : d⁄dX (PowerSeries.log ℝ) * ((1 + X) * (1 - X)) = 1 - X := by
      rw [← mul_assoc, PowerSeries.derivative_log_mul_one_add_X, one_mul]
    have hb : d⁄dX (PowerSeries.rescale (-1 : ℝ) (PowerSeries.log ℝ)) * ((1 + X) * (1 - X)) =
        -(1 + X) := by
      rw [mul_comm (1 + X) (1 - X), ← mul_assoc, h1, neg_one_mul]
    rw [ha, hb]
    ring
  have hneg_ht2 : HasSubst (-t_sub2) := HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_t_sub2])
  set E : PowerSeries ℝ := (PowerSeries.exp ℝ).subst (-t_sub2)
  have hE_deriv : d⁄dX E = -(E * d⁄dX t_sub2) := by
    rw [PowerSeries.derivative_subst hneg_ht2, PowerSeries.derivative_exp, map_neg]
    ring
  have hunit_sub : IsUnit (1 - X : PowerSeries ℝ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨u, hu⟩ := hunit_sub
  have hu_unit : IsUnit (1 - X : PowerSeries ℝ) := ⟨u, hu⟩
  have hu_eq : (u : PowerSeries ℝ) = 1 - X := hu
  have hu_mul : (1 - X : PowerSeries ℝ) * (↑u⁻¹ : PowerSeries ℝ) = 1 := by
    rw [← hu_eq, Units.mul_inv]
  have hdu_inv : d⁄dX (↑u⁻¹ : PowerSeries ℝ) * (1 - X) = (↑u⁻¹ : PowerSeries ℝ) := by
    have h0 : d⁄dX ((1 - X : PowerSeries ℝ) * (↑u⁻¹ : PowerSeries ℝ)) = 0 := by
      rw [hu_mul, derivative_one]
    rw [Derivation.leibniz, map_sub, derivative_one, derivative_X, zero_sub, smul_eq_mul,
      smul_eq_mul] at h0
    linear_combination h0
  have hF_ode : d⁄dX (E * (1 + X)) * (1 - X) = -(E * (1 + X)) := by
    rw [Derivation.leibniz, hE_deriv, map_add, derivative_one, derivative_X, zero_add,
      smul_eq_mul, smul_eq_mul, mul_one]
    have hstep : (E + (1 + X) * -(E * d⁄dX t_sub2)) * (1 - X) =
        -(E * (d⁄dX t_sub2 * ((1 + X) * (1 - X)))) + E * (1 - X) := by ring
    rw [hstep, hderiv_t2]
    ring
  have hquot : E * (1 + X) * (↑u⁻¹ : PowerSeries ℝ) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [derivative_one]
      apply hu_unit.mul_right_cancel
      rw [zero_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have h1 : (E * (1 + X) * d⁄dX (↑u⁻¹ : PowerSeries ℝ) +
          (↑u⁻¹ : PowerSeries ℝ) * d⁄dX (E * (1 + X))) * (1 - X) =
        E * (1 + X) * (d⁄dX (↑u⁻¹ : PowerSeries ℝ) * (1 - X)) +
          (d⁄dX (E * (1 + X)) * (1 - X)) * (↑u⁻¹ : PowerSeries ℝ) := by ring
      rw [h1, hdu_inv, hF_ode]
      ring
    · have hE0 : constantCoeff E = 1 := by
        have hmt : MvPowerSeries.constantCoeff (-t_sub2) = 0 := by
          rw [map_neg, ← PowerSeries.constantCoeff_eq, constantCoeff_t_sub2, neg_zero]
        rw [PowerSeries.constantCoeff_eq,
          PowerSeries.constantCoeff_subst_of_constantCoeff_zero hmt,
          PowerSeries.constantCoeff_exp, map_one]
      have hu0 : constantCoeff (↑u⁻¹ : PowerSeries ℝ) = 1 := by
        have h := congrArg (constantCoeff (R := ℝ)) hu_mul
        simp only [map_mul, map_sub, map_one, constantCoeff_X, sub_zero, one_mul] at h
        exact h
      simp [hE0, hu0]
  calc
    E * (1 + X) = E * (1 + X) * ((↑u⁻¹ : PowerSeries ℝ) * (1 - X)) := by
      rw [mul_comm (↑u⁻¹ : PowerSeries ℝ), hu_mul, mul_one]
    _ = (E * (1 + X) * (↑u⁻¹ : PowerSeries ℝ)) * (1 - X) := by ring
    _ = 1 - X := by rw [hquot, one_mul]

/-! ## The `q`-Hypergeometric Series `G_k(q(x))` (Equation (1)) -/

/-- The `q`-Pochhammer symbol `(a; q)_n = ∏_{j=0}^{n-1} (1 - a q^j)`. -/
def qPochhammer {R : Type*} [CommRing R] (a q : R) (n : ℕ) : R :=
  ∏ j ∈ range n, (1 - a * q ^ j)

/-- Gaussian `q`-binomial polynomial `⌈n ; m⌉_q ∈ ℝ[X]` defined via the `q`-Pascal recurrence. -/
def qBinomPoly : ℕ → ℕ → Polynomial ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 => qBinomPoly n (m + 1) + Polynomial.X ^ (n - m) * qBinomPoly n m

/-- Inner nested sum over `n_{k-1} ≥ ⋯ ≥ n_1 ≥ 0` in Equation (1), given top index `top = n_k`. -/
def Gk_inner : ℕ → ℕ → PowerSeries ℝ → PowerSeries ℝ
  | 0, _, _ => 1
  | 1, _, _ => 1
  | k + 2, top, q =>
    ∑ m ∈ range (top + 1),
      q ^ (2 * m ^ 2 + 2 * m) * Polynomial.aeval (q ^ 2) (qBinomPoly top m) *
        Gk_inner (k + 1) m q

/-- The `n_k`-th summand of Equation (1) evaluated at a formal power series `q`. -/
def Gk_term (k nk : ℕ) (q : PowerSeries ℝ) : PowerSeries ℝ :=
  q ^ nk * qPochhammer q (q ^ 2) nk * Gk_inner k nk q

/-- Vanishing of `(q(x); q(x)^2)_n` to order `n` when `constantCoeff q = 1` (Section 2, para. 1). -/
lemma coeff_qPochhammer_eq_zero_of_lt {q : PowerSeries ℝ} (hq : constantCoeff q = 1) :
    ∀ {n m : ℕ}, m < n → coeff m (qPochhammer q (q ^ 2) n) = 0
  | 0, _, h => by omega
  | n + 1, m, h => by
    unfold qPochhammer
    rw [Finset.prod_range_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff]
      simp [hq]
    · have hp1 : p.1 < n := by omega
      rw [show ∏ j ∈ range n, (1 - q * (q ^ 2) ^ j) = qPochhammer q (q ^ 2) n from rfl]
      rw [coeff_qPochhammer_eq_zero_of_lt hq hp1, zero_mul]

/-- Only terms with `nk ≤ N` contribute to `[x^N] G_k(q(x))` when `constantCoeff q = 1`. -/
lemma coeff_Gk_term_eq_zero_of_lt (k : ℕ) {q : PowerSeries ℝ} (hq : constantCoeff q = 1)
    {nk N : ℕ} (h : N < nk) :
    coeff N (Gk_term k nk q) = 0 := by
  unfold Gk_term
  have hrew : q ^ nk * qPochhammer q (q ^ 2) nk * Gk_inner k nk q =
      qPochhammer q (q ^ 2) nk * (q ^ nk * Gk_inner k nk q) := by ring
  rw [hrew, coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
  rw [coeff_qPochhammer_eq_zero_of_lt hq (by omega : p.1 < nk), zero_mul]

/-- Well-defined formal power series `G_k(q(x))` from Equation (1) for any `q(x)` with `q(0) = 1`. -/
def Gk_subst (k : ℕ) (q : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun N => ∑ nk ∈ range (N + 1), coeff N (Gk_term k nk q)

lemma subst_qPochhammer {t : PowerSeries ℝ} (ht : HasSubst t) (a q : PowerSeries ℝ) (n : ℕ) :
    (qPochhammer a q n).subst t = qPochhammer (a.subst t) (q.subst t) n := by
  unfold qPochhammer
  rw [← PowerSeries.coe_substAlgHom ht, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [map_sub, map_one, map_mul, map_pow, PowerSeries.coe_substAlgHom]

lemma subst_Gk_inner {t : PowerSeries ℝ} (ht : HasSubst t) :
    ∀ (k top : ℕ) (q : PowerSeries ℝ),
      (Gk_inner k top q).subst t = Gk_inner k top (q.subst t)
  | 0, _, _ => by simp [Gk_inner, subst_one' ht]
  | 1, _, _ => by simp [Gk_inner, subst_one' ht]
  | k + 2, top, q => by
    unfold Gk_inner
    rw [← PowerSeries.coe_substAlgHom ht, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, map_pow]
    have hpoly : (PowerSeries.substAlgHom ht) (Polynomial.aeval (q ^ 2) (qBinomPoly top m)) =
        Polynomial.aeval ((q.subst t) ^ 2) (qBinomPoly top m) := by
      rw [← Polynomial.aeval_algHom_apply, PowerSeries.coe_substAlgHom, PowerSeries.subst_pow ht]
    rw [hpoly]
    simp only [PowerSeries.coe_substAlgHom]
    rw [subst_Gk_inner ht (k + 1) m q]

lemma subst_Gk_term {t : PowerSeries ℝ} (ht : HasSubst t) (k nk : ℕ) (q : PowerSeries ℝ) :
    (Gk_term k nk q).subst t = Gk_term k nk (q.subst t) := by
  unfold Gk_term
  rw [PowerSeries.subst_mul ht, PowerSeries.subst_mul ht, PowerSeries.subst_pow ht,
    subst_qPochhammer ht, PowerSeries.subst_pow ht, subst_Gk_inner ht]

/-- Functoriality of formal substitution into `G_k` (Section 2, paragraph 1):
if `q(0) = 1` and `t(0) = 0`, then `(G_k(q)).subst t = G_k(q.subst t)`. -/
theorem Gk_subst_comp (k : ℕ) {q t : PowerSeries ℝ}
    (hq : constantCoeff q = 1) (ht : constantCoeff t = 0) :
    (Gk_subst k q).subst t = Gk_subst k (q.subst t) := by
  have hst : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  ext N
  rw [coeff_subst_eq_sum ht]
  have htrunc : ∀ d ∈ range (N + 1),
      coeff d (Gk_subst k q) = coeff d (∑ nk ∈ range (N + 1), Gk_term k nk q) := by
    intro d hd
    have hdN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [Gk_subst, coeff_mk, map_sum]
    have hsub : range (d + 1) ⊆ range (N + 1) := Finset.range_mono (by omega)
    rw [Finset.sum_subset hsub]
    intro nk hnk hnot
    have hlt : d < nk := by
      simp only [Finset.mem_range] at hnk hnot
      omega
    exact coeff_Gk_term_eq_zero_of_lt k hq hlt
  calc
    ∑ d ∈ range (N + 1), coeff d (Gk_subst k q) * coeff N (t ^ d)
      = ∑ d ∈ range (N + 1),
          coeff d (∑ nk ∈ range (N + 1), Gk_term k nk q) * coeff N (t ^ d) :=
        Finset.sum_congr rfl fun d hd => by rw [htrunc d hd]
    _ = coeff N ((∑ nk ∈ range (N + 1), Gk_term k nk q).subst t) :=
        (coeff_subst_eq_sum ht _ N).symm
    _ = coeff N (∑ nk ∈ range (N + 1), (Gk_term k nk q).subst t) := by
        rw [← PowerSeries.coe_substAlgHom hst, map_sum]
    _ = ∑ nk ∈ range (N + 1), coeff N (Gk_term k nk (q.subst t)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun nk _ => ?_
        rw [subst_Gk_term hst]
    _ = coeff N (Gk_subst k (q.subst t)) := by
        rw [Gk_subst, coeff_mk]

end Conjecture413
