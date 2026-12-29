import Conjecture413.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-!
# Fourier Representation and Uniform Bounds for `C_n`, `S_n(k)`, and `B_n`

This file proves:
1. Trigonometric simplification of `G_{χ_k}^{(0)}(r)` (page 3).
2. Equation (7) (Fourier representation of `C_n`) deduced directly from Equation (6)
   via Mathlib's `hasSum_one_div_nat_pow_mul_sin`.
3. Equation (10): `C_n = (4 / π) * ((2k + 1) / π)^(2n) * (2n)! * S_n(k)` for `n ≥ 1`.
4. Bounds on `c_k`, `|R_n(k)| < 7 / 108`, Equation (11) (`S_n(k) > 0.801`),
   and Equation (12) (`0.860 < S_j(k) / S_n(k) < 1.162`).
5. Strict positivity `C_n > 0` and `B_n > 0` for all `n ≥ 0` and `k ≥ 1`.
-/

noncomputable section

open scoped Nat Real BigOperators Topology
open Finset Filter

namespace Conjecture413

/-! ## Trigonometric simplification of `G_{χ_k}^{(0)}(r)` -/

/-- Exact trigonometric simplification of the character sum `G_{χ_k}^{(0)}(r)` (page 3). -/
theorem G_chi_0_eq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    G_chi_0 k r =
      (8 / Real.sqrt (M k)) * Real.sin (π * r / 2) *
        Real.cos (π * r / (2 * (2 * k + 1 : ℝ))) := by
  unfold G_chi_0
  rw [sum_Icc_chi hk]
  have hM : (M k : ℝ) = 2 * (2 * k + 1 : ℝ) := by unfold M; push_cast; ring
  have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := ne_of_gt (two_k_add_one_pos k)
  have hMne : (M k : ℝ) ≠ 0 := M_cast_ne_zero k
  have hsin1 : Real.sin (2 * π * ((3 * k + 1 : ℕ) : ℝ) * r / M k) =
      -Real.sin (2 * π * ((k + 1 : ℕ) : ℝ) * r / M k) := by
    have harg : 2 * π * ((3 * k + 1 : ℕ) : ℝ) * r / M k =
        -(2 * π * ((k + 1 : ℕ) : ℝ) * r / M k) + (r : ℝ) * (2 * π) := by
      rw [hM]; push_cast; field_simp; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  have hsin2 : Real.sin (2 * π * ((3 * k + 2 : ℕ) : ℝ) * r / M k) =
      -Real.sin (2 * π * (k : ℝ) * r / M k) := by
    have harg : 2 * π * ((3 * k + 2 : ℕ) : ℝ) * r / M k =
        -(2 * π * (k : ℝ) * r / M k) + (r : ℝ) * (2 * π) := by
      rw [hM]; push_cast; field_simp; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  rw [hsin1, hsin2]
  have hsum : Real.sin (2 * π * ((k + 1 : ℕ) : ℝ) * r / M k) +
      Real.sin (2 * π * (k : ℝ) * r / M k) =
      2 * Real.sin (π * r / 2) * Real.cos (π * r / (2 * (2 * k + 1 : ℝ))) := by
    rw [Real.sin_add_sin]
    have h1 : (2 * π * ((k + 1 : ℕ) : ℝ) * r / M k + 2 * π * (k : ℝ) * r / M k) / 2 =
        π * r / 2 := by
      rw [hM]; push_cast; field_simp; ring
    have h2 : (2 * π * ((k + 1 : ℕ) : ℝ) * r / M k - 2 * π * (k : ℝ) * r / M k) / 2 =
        π * r / (2 * (2 * k + 1 : ℝ)) := by
      rw [hM]; push_cast; field_simp; ring
    rw [h1, h2]
  have : Real.sin (2 * π * (k : ℝ) * r / M k) + Real.sin (2 * π * ((k + 1 : ℕ) : ℝ) * r / M k) -
      -Real.sin (2 * π * ((k + 1 : ℕ) : ℝ) * r / M k) - -Real.sin (2 * π * (k : ℝ) * r / M k) =
      2 * (Real.sin (2 * π * ((k + 1 : ℕ) : ℝ) * r / M k) +
        Real.sin (2 * π * (k : ℝ) * r / M k)) := by ring
  rw [this, hsum]
  ring

lemma G_chi_0_even {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    G_chi_0 k (2 * j) = 0 := by
  rw [G_chi_0_eq hk (2 * j)]
  have harg : π * ((2 * j : ℕ) : ℝ) / 2 = (j : ℝ) * π := by push_cast; ring
  rw [harg, Real.sin_nat_mul_pi]
  ring

lemma G_chi_0_odd {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    G_chi_0 k (2 * j + 1) =
      (8 / Real.sqrt (M k)) * (-1 : ℝ) ^ j *
        Real.cos ((2 * j + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ))) := by
  rw [G_chi_0_eq hk (2 * j + 1)]
  have hsin : Real.sin (π * ((2 * j + 1 : ℕ) : ℝ) / 2) = (-1 : ℝ) ^ j := by
    have harg : π * ((2 * j + 1 : ℕ) : ℝ) / 2 = π / 2 + (j : ℝ) * π := by push_cast; ring
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    ring
  have hcos : π * ((2 * j + 1 : ℕ) : ℝ) / (2 * (2 * k + 1 : ℝ)) =
      (2 * j + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ)) := by push_cast; ring
  rw [hsin, hcos]

/-! ## Proof of Equations (7) and (10) from Equation (6) -/

/-- Auxiliary `HasSum` for the Fourier series in Equation (7). -/
lemma hasSum_G_chi_0_div_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    HasSum (fun r : ℕ => G_chi_0 k r / (r : ℝ) ^ (2 * n + 1))
      (C k n / (((M k : ℝ) / (2 * π)) ^ (2 * n + 1) * ((2 * n)! : ℝ) / Real.sqrt (M k))) := by
  have hMpos : (0 : ℝ) < M k := M_cast_pos k
  have hu : (k : ℝ) / (M k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hMpos]; unfold M; push_cast; linarith
  have hv : ((k : ℝ) + 1) / (M k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hMpos]; unfold M; push_cast; linarith
  have h1 := hasSum_one_div_nat_pow_mul_sin (Nat.ne_of_gt hn) hu
  have h2 := hasSum_one_div_nat_pow_mul_sin (Nat.ne_of_gt hn) hv
  have h12 := (h1.add h2).mul_left (4 / Real.sqrt (M k))
  have hfun : (fun r : ℕ =>
      (4 / Real.sqrt (M k)) *
        (1 / (r : ℝ) ^ (2 * n + 1) * Real.sin (2 * π * r * ((k : ℝ) / M k)) +
         1 / (r : ℝ) ^ (2 * n + 1) * Real.sin (2 * π * r * (((k : ℝ) + 1) / M k)))) =
      (fun r : ℕ => G_chi_0 k r / (r : ℝ) ^ (2 * n + 1)) := by
    ext r
    have hG : G_chi_0 k r = (4 / Real.sqrt (M k)) *
        (Real.sin (2 * π * r * ((k : ℝ) / M k)) +
         Real.sin (2 * π * r * (((k : ℝ) + 1) / M k))) := by
      rw [G_chi_0_eq hk r, Real.sin_add_sin]
      have hM : (M k : ℝ) = 2 * (2 * k + 1 : ℝ) := by unfold M; push_cast; ring
      have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := ne_of_gt (two_k_add_one_pos k)
      have hcos_even : Real.cos ((2 * π * r * ((k : ℝ) / M k) -
          2 * π * r * (((k : ℝ) + 1) / M k)) / 2) =
          Real.cos (π * r / (2 * (2 * k + 1 : ℝ))) := by
        rw [← Real.cos_neg]
        congr 1; rw [hM]; field_simp; ring
      have hsin_arg : (2 * π * r * ((k : ℝ) / M k) +
          2 * π * r * (((k : ℝ) + 1) / M k)) / 2 = π * r / 2 := by
        rw [hM]; field_simp; ring
      rw [hsin_arg, hcos_even]
      ring
    rw [hG]
    ring
  rw [hfun] at h12
  convert h12 using 1
  rw [C_eq_two_mul hk n]
  change _ = (4 / Real.sqrt (M k)) *
    ((-1 : ℝ) ^ (n + 1) * (2 * π) ^ (2 * n + 1) / 2 / ((2 * n + 1)! : ℝ) *
        bernoulliFun (2 * n + 1) ((k : ℝ) / M k) +
     (-1 : ℝ) ^ (n + 1) * (2 * π) ^ (2 * n + 1) / 2 / ((2 * n + 1)! : ℝ) *
        bernoulliFun (2 * n + 1) (((k : ℝ) + 1) / M k))
  have hpi : (2 * π) ≠ 0 := by positivity
  have hsq : Real.sqrt (M k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hfac : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have hfac_succ : ((2 * n + 1)! : ℝ) = (2 * n + 1 : ℝ) * ((2 * n)! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac_succ]
  have hMne : (M k : ℝ) ≠ 0 := M_cast_ne_zero k
  have hsign : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, pow_succ (M k : ℝ) (2 * n)]
  field_simp [hpi, hsq, hfac, h2n1, hMne]
  rw [Real.sq_sqrt (le_of_lt hMpos)]
  ring

/-- **Equation (7)**: Fourier series representation of `C_n` for `n ≥ 1`. -/
theorem C_eq_fourier {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    C k n =
      ((M k : ℝ) / (2 * π)) ^ (2 * n + 1) * (((2 * n)! : ℝ) / Real.sqrt (M k)) *
        ∑' r : ℕ, G_chi_0 k r / (r : ℝ) ^ (2 * n + 1) := by
  have h := (hasSum_G_chi_0_div_pow hk hn).tsum_eq
  rw [h]
  have hMpos : (0 : ℝ) < M k := M_cast_pos k
  have hpi : (2 * π) ≠ 0 := by positivity
  have hsq : Real.sqrt (M k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hfac : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hMne : (M k : ℝ) ≠ 0 := M_cast_ne_zero k
  field_simp [hpi, hsq, hfac, hMne]

/-- Summability of the defining series of `S_n(k)` for `n ≥ 1`. -/
lemma summable_S_n_term (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun j : ℕ =>
      (-1 : ℝ) ^ j * Real.cos ((2 * j + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ))) /
        ((2 * j + 1 : ℝ) ^ (2 * n + 1))) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 3) ?_ ?_
  · have h3 : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 3) := by
      simp
    exact ((summable_nat_add_iff 1).mpr h3).congr fun j => by push_cast; rfl
  · intro j
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * j + 1)]
    have hcos : |Real.cos ((2 * j + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ)))| ≤ 1 :=
      Real.abs_cos_le_one _
    have hpow : ((j : ℝ) + 1) ^ 3 ≤ (2 * j + 1 : ℝ) ^ (2 * n + 1) := by
      calc
        ((j : ℝ) + 1) ^ 3 ≤ (2 * j + 1 : ℝ) ^ 3 := by
          gcongr; linarith
        _ ≤ (2 * j + 1 : ℝ) ^ (2 * n + 1) :=
          pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * j + 1) (by omega)
    calc
      |Real.cos _| / (2 * j + 1 : ℝ) ^ (2 * n + 1)
        ≤ 1 / (2 * j + 1 : ℝ) ^ (2 * n + 1) := by gcongr
      _ ≤ 1 / ((j : ℝ) + 1) ^ 3 := by gcongr

/-- **Equation (10)**: `C_n = (4 / π) * ((2k + 1) / π)^(2n) * (2n)! * S_n(k)` for `n ≥ 1`. -/
theorem C_eq_S_n {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    C k n =
      (4 / π) * ((2 * k + 1 : ℝ) / π) ^ (2 * n) * ((2 * n)! : ℝ) * S_n k n := by
  let f : ℕ → ℝ := fun r => G_chi_0 k r / (r : ℝ) ^ (2 * n + 1)
  have hsum : HasSum f
      (C k n / (((M k : ℝ) / (2 * π)) ^ (2 * n + 1) * ((2 * n)! : ℝ) / Real.sqrt (M k))) :=
    hasSum_G_chi_0_div_pow hk hn
  have he : HasSum (fun j : ℕ => f (2 * j)) 0 := by
    have hzero : (fun j : ℕ => f (2 * j)) = fun _ => 0 := by
      ext j; dsimp [f]; rw [G_chi_0_even hk j, zero_div]
    rw [hzero]; exact hasSum_zero
  have ho : HasSum (fun j : ℕ => f (2 * j + 1)) ((8 / Real.sqrt (M k)) * S_n k n) := by
    have hS : HasSum (fun j : ℕ =>
        (8 / Real.sqrt (M k)) *
          ((-1 : ℝ) ^ j * Real.cos ((2 * j + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ))) /
            ((2 * j + 1 : ℝ) ^ (2 * n + 1)))) ((8 / Real.sqrt (M k)) * S_n k n) :=
      (summable_S_n_term k hn).hasSum.mul_left (8 / Real.sqrt (M k))
    refine hS.congr_fun fun j => ?_
    dsimp [f]
    rw [G_chi_0_odd hk j]
    push_cast
    ring
  have hboth : HasSum f (0 + (8 / Real.sqrt (M k)) * S_n k n) :=
    HasSum.even_add_odd (f := f) he ho
  have heq := hsum.unique hboth
  rw [zero_add] at heq
  have hMpos : (0 : ℝ) < M k := M_cast_pos k
  have hMdef : (M k : ℝ) = 2 * (2 * k + 1 : ℝ) := by unfold M; push_cast; ring
  have hsq_ne : Real.sqrt (M k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hsq_sq : Real.sqrt (M k) ^ 2 = (M k : ℝ) := Real.sq_sqrt (le_of_lt hMpos)
  have hpi : π ≠ 0 := ne_of_gt Real.pi_pos
  have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := ne_of_gt (two_k_add_one_pos k)
  have hfac : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hMne : (M k : ℝ) ≠ 0 := M_cast_ne_zero k
  have hdenom_ne :
      (((M k : ℝ) / (2 * π)) ^ (2 * n + 1) * ((2 * n)! : ℝ) / Real.sqrt (M k)) ≠ 0 := by
    positivity
  rw [div_eq_iff hdenom_ne] at heq
  rw [heq]
  have hMdiv : (M k : ℝ) / (2 * π) = (2 * k + 1 : ℝ) / π := by
    rw [hMdef]; field_simp
  rw [hMdiv, pow_succ]
  have hsq_factor : (8 / Real.sqrt (M k)) *
      (((2 * k + 1 : ℝ) / π) ^ (2 * n) * ((2 * k + 1 : ℝ) / π) * ((2 * n)! : ℝ) /
        Real.sqrt (M k)) =
      (8 / (Real.sqrt (M k) ^ 2)) * ((2 * k + 1 : ℝ) / π) *
        ((2 * k + 1 : ℝ) / π) ^ (2 * n) * ((2 * n)! : ℝ) := by
    ring
  rw [mul_assoc (8 / Real.sqrt (M k)) (S_n k n), mul_comm (S_n k n), ← mul_assoc]
  rw [hsq_factor, hsq_sq, hMdef]
  field_simp [hpi, h2k1]
  ring

/-! ## Uniform Bounds on `c_k`, `R_n(k)`, and `S_n(k)` -/

/-- Bounds `√3 / 2 ≤ c_k < 1` for all `k ≥ 1`. -/
theorem c_k_bounds {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt 3 / 2 ≤ c_k k ∧ c_k k < 1 := by
  unfold c_k
  have hpos : 0 < π / (2 * (2 * k + 1 : ℝ)) := by positivity
  have hle : π / (2 * (2 * k + 1 : ℝ)) ≤ π / 6 := by
    gcongr
    have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have hle_pi : π / (2 * (2 * k + 1 : ℝ)) ≤ π := by linarith [Real.pi_pos]
  constructor
  · rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨le_of_lt hpos, hle_pi⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
  · calc
      Real.cos (π / (2 * (2 * k + 1 : ℝ))) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hpos, hle_pi⟩ hpos
      _ = 1 := Real.cos_zero

/-- Remainder series identity: `R_n(k) = ∑'_{j=0}^∞ term(j + 1)`. -/
lemma R_n_eq_tsum (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    R_n k n =
      ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) *
        Real.cos ((2 * (j + 1 : ℕ) + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ))) /
        ((2 * (j + 1 : ℕ) + 1 : ℝ) ^ (2 * n + 1)) := by
  unfold R_n S_n
  have h := (summable_S_n_term k hn).tsum_eq_zero_add
  rw [h]
  have h0 : (-1 : ℝ) ^ 0 * Real.cos ((2 * (0 : ℕ) + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ))) /
      ((2 * (0 : ℕ) + 1 : ℝ) ^ (2 * n + 1)) = c_k k := by
    unfold c_k; simp
  rw [h0, add_sub_cancel_left]

/-- Elementary telescoping bound: `∑'_{m=0}^∞ 1 / (2m + 5)^3 < 1 / 36`. -/
lemma tsum_odd_cube_tail_lt :
    ∑' m : ℕ, (1 : ℝ) / (2 * m + 5 : ℝ) ^ 3 < 1 / 36 := by
  let a : ℕ → ℝ := fun m => 1 / (4 * (2 * m + 3 : ℝ) ^ 2)
  have htel_nonneg : ∀ m : ℕ, 0 ≤ a m - a (m + 1) := by
    intro m
    dsimp [a]
    apply sub_nonneg.mpr
    gcongr
    linarith
  have hterm_lt : ∀ m : ℕ, (1 : ℝ) / (2 * m + 5 : ℝ) ^ 3 < a m - a (m + 1) := by
    intro m
    dsimp [a]
    have hu : (0 : ℝ) < 2 * m + 3 := by positivity
    have hv : (0 : ℝ) < 2 * m + 5 := by positivity
    rw [sub_pos.symm]
    have hdiff :
        1 / (4 * (2 * m + 3 : ℝ) ^ 2) - 1 / (4 * (2 * ((m + 1 : ℕ) : ℝ) + 3) ^ 2) -
          1 / (2 * m + 5 : ℝ) ^ 3 =
        (6 * (m : ℝ) + 11) / ((2 * m + 3 : ℝ) ^ 2 * (2 * m + 5 : ℝ) ^ 3) := by
      push_cast
      field_simp [ne_of_gt hu, ne_of_gt hv]
      ring
    rw [hdiff]
    positivity
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 4 * (2 * (m : ℝ) + 3) ^ 2) atTop atTop := by
      refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) ?_
      have hlin : Tendsto (fun m : ℕ => 2 * (m : ℝ) + 3) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact (tendsto_inv_atTop_zero.comp h1).congr fun m => by simp [a]
  have htel_hasSum : HasSum (fun m : ℕ => a m - a (m + 1)) (1 / 36) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg htel_nonneg]
    have hsum_eq : (fun N : ℕ => ∑ m ∈ range N, (a m - a (m + 1))) =
        fun N : ℕ => a 0 - a N := by
      ext N
      exact Finset.sum_range_sub' a N
    rw [hsum_eq]
    have ha0 : a 0 = 1 / 36 := by dsimp [a]; norm_num
    rw [ha0]
    simpa using tendsto_const_nhds.sub ha_tendsto
  have hs_left : Summable (fun m : ℕ => (1 : ℝ) / (2 * m + 5 : ℝ) ^ 3) :=
    Summable.of_nonneg_of_le (fun m => by positivity) (fun m => le_of_lt (hterm_lt m))
      htel_hasSum.summable
  calc
    ∑' m : ℕ, (1 : ℝ) / (2 * m + 5 : ℝ) ^ 3
      < ∑' m : ℕ, (a m - a (m + 1)) :=
        hs_left.tsum_lt_tsum (i := 0) (fun m => le_of_lt (hterm_lt m)) (hterm_lt 0)
          htel_hasSum.summable
    _ = 1 / 36 := htel_hasSum.tsum_eq

/-- Strict bound `|R_n(k)| < 7 / 108` for all `k ≥ 1` and `n ≥ 1`. -/
theorem abs_R_n_lt {k n : ℕ} (_hk : 1 ≤ k) (hn : 1 ≤ n) :
    |R_n k n| < 7 / 108 := by
  rw [R_n_eq_tsum k hn]
  have hs_tail : Summable (fun j : ℕ => (1 : ℝ) / (2 * (j + 1 : ℕ) + 1 : ℝ) ^ 3) := by
    have h3 : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 3) := by simp
    refine Summable.of_nonneg_of_le (fun j => by positivity) (f := fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 3)
      ?_ (((summable_nat_add_iff 1).mpr h3).congr fun j => by push_cast; rfl)
    intro j
    gcongr
    push_cast
    linarith
  have hnorm_le : ∀ j : ℕ,
      ‖(-1 : ℝ) ^ (j + 1) *
        Real.cos ((2 * (j + 1 : ℕ) + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ))) /
        ((2 * (j + 1 : ℕ) + 1 : ℝ) ^ (2 * n + 1))‖ ≤
      (1 : ℝ) / (2 * (j + 1 : ℕ) + 1 : ℝ) ^ 3 := by
    intro j
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * (j + 1 : ℕ) + 1)]
    have hcos : |Real.cos ((2 * (j + 1 : ℕ) + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ)))| ≤ 1 :=
      Real.abs_cos_le_one _
    have hpow : (2 * (j + 1 : ℕ) + 1 : ℝ) ^ 3 ≤ (2 * (j + 1 : ℕ) + 1 : ℝ) ^ (2 * n + 1) :=
      pow_le_pow_right₀ (by push_cast; linarith) (by omega)
    calc
      |Real.cos ((2 * (j + 1 : ℕ) + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ)))| /
          (2 * (j + 1 : ℕ) + 1 : ℝ) ^ (2 * n + 1)
        ≤ 1 / (2 * (j + 1 : ℕ) + 1 : ℝ) ^ (2 * n + 1) := by gcongr
      _ ≤ 1 / (2 * (j + 1 : ℕ) + 1 : ℝ) ^ 3 := by gcongr
  have hsplit : ∑' j : ℕ, (1 : ℝ) / (2 * (j + 1 : ℕ) + 1 : ℝ) ^ 3 =
      1 / 27 + ∑' m : ℕ, (1 : ℝ) / (2 * m + 5 : ℝ) ^ 3 := by
    rw [hs_tail.tsum_eq_zero_add]
    congr 1
    · norm_num
    · congr 1; ext m; push_cast; ring
  calc
    |∑' j : ℕ, (-1 : ℝ) ^ (j + 1) *
        Real.cos ((2 * (j + 1 : ℕ) + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ))) /
        ((2 * (j + 1 : ℕ) + 1 : ℝ) ^ (2 * n + 1))|
      ≤ ∑' j : ℕ, ‖(-1 : ℝ) ^ (j + 1) *
        Real.cos ((2 * (j + 1 : ℕ) + 1 : ℝ) * π / (2 * (2 * k + 1 : ℝ))) /
        ((2 * (j + 1 : ℕ) + 1 : ℝ) ^ (2 * n + 1))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hs_tail)
    _ ≤ ∑' j : ℕ, (1 : ℝ) / (2 * (j + 1 : ℕ) + 1 : ℝ) ^ 3 :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hs_tail).tsum_le_tsum
            hnorm_le hs_tail
    _ = 1 / 27 + ∑' m : ℕ, (1 : ℝ) / (2 * m + 5 : ℝ) ^ 3 := hsplit
    _ < 1 / 27 + 1 / 36 := by linarith [tsum_odd_cube_tail_lt]
    _ = 7 / 108 := by norm_num

/-- **Equation (11)**: `S_n(k) > √3 / 2 - 7 / 108 > 0.801 > 0` for all `k ≥ 1, n ≥ 1`. -/
theorem S_n_gt_sqrt3_sub {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Real.sqrt 3 / 2 - 7 / 108 < S_n k n := by
  have hc := (c_k_bounds hk).1
  have hR := (abs_lt.mp (abs_R_n_lt hk hn)).1
  have hdef : S_n k n = c_k k + R_n k n := by unfold R_n; ring
  linarith

theorem S_n_gt {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (801 / 1000 : ℝ) < S_n k n := by
  have h1 := S_n_gt_sqrt3_sub hk hn
  have hsqrt : (23377 / 13500 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by positivity)]
    norm_num
  linarith

theorem S_n_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < S_n k n :=
  lt_trans (by norm_num) (S_n_gt hk hn)

/-- **Equation (12)**: Uniform ratio bounds `0.860 < S_j(k) / S_n(k) < 1.162`
for all `k ≥ 1` and `j, n ≥ 1`. -/
theorem S_n_ratio_lt {k j n : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hn : 1 ≤ n) :
    S_n k j / S_n k n < 1162 / 1000 := by
  have hc := (c_k_bounds hk).1
  have hRj := (abs_lt.mp (abs_R_n_lt hk hj)).2
  have hRn := (abs_lt.mp (abs_R_n_lt hk hn)).1
  have hSj : S_n k j < c_k k + 7 / 108 := by unfold R_n at hRj; linarith
  have hSn : c_k k - 7 / 108 < S_n k n := by unfold R_n at hRn; linarith
  have hsqrt : (15134 / 8748 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by positivity)]
    norm_num
  have hden_pos : 0 < c_k k - 7 / 108 := by linarith
  have hSn_pos : 0 < S_n k n := S_n_pos hk hn
  rw [div_lt_iff₀ hSn_pos]
  -- `S_j(k) < c_k + 7/108 < 1.162 * (c_k - 7/108) < 1.162 * S_n(k)`
  nlinarith

theorem S_n_ratio_gt {k j n : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (860 / 1000 : ℝ) < S_n k j / S_n k n := by
  have hinv := S_n_ratio_lt hk hn hj
  have hSj_pos : 0 < S_n k j := S_n_pos hk hj
  have hSn_pos : 0 < S_n k n := S_n_pos hk hn
  rw [div_lt_iff₀ hSj_pos] at hinv
  rw [lt_div_iff₀ hSn_pos]
  nlinarith

/-! ## Strict Positivity of `C_n` and `B_n` -/

theorem C_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 0 < C k n := by
  cases n with
  | zero => rw [C_zero hk]; norm_num
  | succ n =>
    rw [C_eq_S_n hk (Nat.succ_pos n)]
    have hS := S_n_pos hk (Nat.succ_pos n)
    positivity

theorem B_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 0 < B k n := by
  unfold B
  apply mul_pos (by positivity)
  have hmem : n ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_self n)
  calc
    0 < (Nat.choose n n : ℝ) * (k : ℝ) ^ (2 * (n - n)) * C k n := by
      simp only [Nat.choose_self, Nat.sub_self, mul_zero, pow_zero, Nat.cast_one, one_mul]
      exact C_pos hk n
    _ ≤ ∑ j ∈ range (n + 1), (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) * C k j := by
      refine Finset.single_le_sum (f := fun j => (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) * C k j)
        (fun j _ => ?_) hmem
      have hC := le_of_lt (C_pos hk j)
      positivity

end Conjecture413
