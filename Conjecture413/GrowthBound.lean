import Conjecture413.FourierBounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-!
# Uniform Growth Bound on `B_m / B_{m-1}` (Lemma 3)

This file proves **Lemma 3** of the paper:
For all integers `k ≥ 1` and `m ≥ 2`,
  `B_m / B_{m-1} > m * (m - 1) / 2`.

It establishes:
- Case `m = 2` directly from Equations (5), (9), (10), (11).
- Equation (14): for all `n ≥ 2` and `k ≥ 1`,
  `C_n / (2k + 1)^n < B_n < 1.80 * C_n / (2k + 1)^n`.
- Case `m ≥ 3` by combining Equation (14) with Equations (10) and (12).
-/

noncomputable section

open scoped Nat Real BigOperators
open Finset

namespace Conjecture413

/-! ## Lower bound on `B_n` -/

/-- Lower bound of Equation (14): `C_n / (2k + 1)^n < B_n` for `n ≥ 1, k ≥ 1`. -/
theorem B_gt_C_div_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    C k n / ((2 * k + 1 : ℝ) ^ n) < B k n := by
  unfold B
  rw [one_div, ← div_eq_inv_mul]
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [Finset.sum_range_succ]
  have hlast : (Nat.choose n n : ℝ) * (k : ℝ) ^ (2 * (n - n)) * C k n = C k n := by
    simp
  rw [hlast]
  have hpos_sum : 0 < ∑ j ∈ range n, (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) * C k j := by
    have h0 : 0 ∈ range n := mem_range.mpr hn
    calc
      0 < (Nat.choose n 0 : ℝ) * (k : ℝ) ^ (2 * (n - 0)) * C k 0 := by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul, C_zero hk, mul_one]
        positivity
      _ ≤ ∑ j ∈ range n, (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) * C k j := by
        refine Finset.single_le_sum
          (f := fun j => (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) * C k j)
          (fun j _ => ?_) h0
        have hC := le_of_lt (C_pos hk j)
        positivity
  linarith

/-! ## Case `m = 2` of Lemma 3 -/

lemma lemma_3_two {k : ℕ} (hk : 1 ≤ k) :
    B k 2 / B k 1 > (2 : ℝ) * (2 - 1) / 2 := by
  have hB2 : C k 2 / ((2 * k + 1 : ℝ) ^ 2) < B k 2 := B_gt_C_div_pow hk (by omega)
  have hC2 := C_eq_S_n hk (by omega : 1 ≤ 2)
  have hS2 := S_n_gt hk (by omega : 1 ≤ 2)
  have hB1 : B k 1 = (k : ℝ) := B_one hk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hquad : 9 * (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
    nlinarith
  have hpi_pos : 0 < π := Real.pi_pos
  have hpi_lt : π < 3.1416 := Real.pi_lt_d4
  have hC2_simp : C k 2 / ((2 * k + 1 : ℝ) ^ 2) =
      (96 / π ^ 5) * (2 * (k : ℝ) + 1) ^ 2 * S_n k 2 := by
    rw [hC2]
    have hfac : ((2 * 2)! : ℝ) = 24 := by norm_num
    rw [hfac, div_pow]
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := ne_of_gt (two_k_add_one_pos k)
    field_simp [ne_of_gt hpi_pos, h2k1]
    ring
  rw [hB1, gt_iff_lt, lt_div_iff₀ hkpos]
  have hpi5 : π ^ 5 < (3.1416 : ℝ) ^ 5 := by gcongr
  have h96 : (96 / (3.1416 : ℝ) ^ 5) * (9 * (k : ℝ)) * (801 / 1000 : ℝ) <
      (96 / π ^ 5) * (2 * (k : ℝ) + 1) ^ 2 * S_n k 2 := by
    have h1 : (96 / (3.1416 : ℝ) ^ 5) < 96 / π ^ 5 := by gcongr
    have h2 : (96 / (3.1416 : ℝ) ^ 5) * (9 * (k : ℝ)) <
        (96 / π ^ 5) * (2 * (k : ℝ) + 1) ^ 2 := by
      calc
        (96 / (3.1416 : ℝ) ^ 5) * (9 * (k : ℝ))
          < (96 / π ^ 5) * (9 * (k : ℝ)) := by gcongr
        _ ≤ (96 / π ^ 5) * (2 * (k : ℝ) + 1) ^ 2 := by gcongr
    calc
      (96 / (3.1416 : ℝ) ^ 5) * (9 * (k : ℝ)) * (801 / 1000 : ℝ)
        < (96 / π ^ 5) * (2 * (k : ℝ) + 1) ^ 2 * (801 / 1000 : ℝ) := by gcongr
      _ < (96 / π ^ 5) * (2 * (k : ℝ) + 1) ^ 2 * S_n k 2 := by gcongr
  have hnum : (2 : ℝ) * (2 - 1) / 2 * (k : ℝ) <
      (96 / (3.1416 : ℝ) ^ 5) * (9 * (k : ℝ)) * (801 / 1000 : ℝ) := by
    have hconst : (1 : ℝ) < (96 / (3.1416 : ℝ) ^ 5) * 9 * (801 / 1000 : ℝ) := by norm_num
    nlinarith
  linarith

/-! ## Combinatorial and Series Bounds for Equation (14) -/

/-- Vandermonde inequality: `choose n d ≤ choose (2n) (2d)`. -/
lemma choose_le_choose_two_mul (n d : ℕ) :
    Nat.choose n d ≤ Nat.choose (2 * n) (2 * d) := by
  have hvand := Nat.add_choose_eq n n (2 * d)
  rw [show n + n = 2 * n by omega] at hvand
  rw [hvand]
  have hmem : (d, d) ∈ Finset.antidiagonal (2 * d) := by
    simp [Finset.mem_antidiagonal]; omega
  calc
    Nat.choose n d ≤ Nat.choose n d * Nat.choose n d := Nat.le_mul_self _
    _ ≤ ∑ p ∈ Finset.antidiagonal (2 * d), Nat.choose n p.1 * Nat.choose n p.2 :=
      Finset.single_le_sum (f := fun p : ℕ × ℕ => Nat.choose n p.1 * Nat.choose n p.2)
        (fun _ _ => Nat.zero_le _) hmem

/-- Combinatorial upper bound for `d ≤ n`:
`choose n (n - d) * (2*(n-d))! / (2n)! ≤ 1 / (2d)!`. -/
lemma choose_mul_factorial_div_le {n d : ℕ} (hdn : d ≤ n) :
    (Nat.choose n (n - d) : ℝ) * ((2 * (n - d))! : ℝ) / ((2 * n)! : ℝ) ≤
      1 / ((2 * d)! : ℝ) := by
  have h2n_pos : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2d_pos : (0 : ℝ) < ((2 * d)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ h2n_pos h2d_pos, one_mul, Nat.choose_symm hdn]
  have hnat : Nat.choose n d * (2 * (n - d))! * (2 * d)! ≤ (2 * n)! := by
    have h1 := choose_le_choose_two_mul n d
    have h2 : Nat.choose (2 * n) (2 * d) * (2 * d)! * (2 * n - 2 * d)! = (2 * n)! :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hsub : 2 * n - 2 * d = 2 * (n - d) := by omega
    rw [hsub] at h2
    calc
      Nat.choose n d * (2 * (n - d))! * (2 * d)!
        = Nat.choose n d * (2 * d)! * (2 * (n - d))! := by ring
      _ ≤ Nat.choose (2 * n) (2 * d) * (2 * d)! * (2 * (n - d))! := by gcongr
      _ = (2 * n)! := h2
  exact_mod_cast hnat

/-- Sharper bound for `d = 1` and `n ≥ 2`:
`choose n (n - 1) * (2*(n-1))! / (2n)! ≤ 1 / 6`. -/
lemma choose_mul_factorial_div_one {n : ℕ} (hn : 2 ≤ n) :
    (Nat.choose n (n - 1) : ℝ) * ((2 * (n - 1))! : ℝ) / ((2 * n)! : ℝ) ≤ 1 / 6 := by
  have h2n_pos : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ h2n_pos (by norm_num : (0 : ℝ) < 6), one_mul]
  have hch : Nat.choose n (n - 1) = n := by
    rw [Nat.choose_symm (by omega), Nat.choose_one_right]
  rw [hch]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : 2 * (m + 2 - 1) = 2 * m + 2 := by omega
  have h2n : 2 * (m + 2) = (2 * m + 2) + 2 := by omega
  rw [hsub, h2n, Nat.factorial_succ (2 * m + 3), Nat.factorial_succ (2 * m + 2)]
  push_cast
  have hfac_pos : (0 : ℝ) < ((2 * m + 2)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 : ((m : ℝ) + 2) * 6 ≤ (2 * (m : ℝ) + 3 + 1) * (2 * (m : ℝ) + 2 + 1) := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  nlinarith

/-- Geometric tail bound for even Taylor terms of `cosh(π/2)` starting at `d = 4`:
`((π / 2)^(2*(m+4))) / (2*(m+4))! ≤ ((π / 2)^8 / 8!) * (1 / 30)^m`. -/
lemma pi_div_two_even_term_le (m : ℕ) :
    (π / 2) ^ (2 * (m + 4)) / ((2 * (m + 4))! : ℝ) ≤
      ((π / 2) ^ 8 / (8! : ℝ)) * (1 / 30 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpi_lt : π < 3.1416 := Real.pi_lt_d4
    have hpi_pos : 0 < π := Real.pi_pos
    have hstep_pow : (π / 2) ^ (2 * (m + 1 + 4)) =
        (π / 2) ^ (2 * (m + 4)) * (π / 2) ^ 2 := by
      have h1 : 2 * (m + 1 + 4) = 2 * (m + 4) + 2 := by omega
      rw [h1, pow_add]
    have hstep_fac : ((2 * (m + 1 + 4))! : ℝ) =
        ((2 * (m + 4))! : ℝ) * ((2 * m + 9 : ℝ) * (2 * m + 10 : ℝ)) := by
      have h1 : 2 * (m + 1 + 4) = (2 * (m + 4)) + 2 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hstep_pow, hstep_fac, pow_succ]
    have hratio : (π / 2) ^ 2 / ((2 * m + 9 : ℝ) * (2 * m + 10 : ℝ)) ≤ 1 / 30 := by
      have hnum : (π / 2) ^ 2 ≤ (3.1416 / 2 : ℝ) ^ 2 := by gcongr
      have hden : (90 : ℝ) ≤ (2 * m + 9 : ℝ) * (2 * m + 10 : ℝ) := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      calc
        (π / 2) ^ 2 / ((2 * m + 9 : ℝ) * (2 * m + 10 : ℝ))
          ≤ (3.1416 / 2 : ℝ) ^ 2 / 90 := by gcongr
        _ ≤ 1 / 30 := by norm_num
    calc
      (π / 2) ^ (2 * (m + 4)) * (π / 2) ^ 2 /
          (((2 * (m + 4))! : ℝ) * ((2 * m + 9 : ℝ) * (2 * m + 10 : ℝ)))
        = ((π / 2) ^ (2 * (m + 4)) / ((2 * (m + 4))! : ℝ)) *
          ((π / 2) ^ 2 / ((2 * m + 9 : ℝ) * (2 * m + 10 : ℝ))) := mul_div_mul_comm _ _ _ _
      _ ≤ (((π / 2) ^ 8 / (8! : ℝ)) * (1 / 30 : ℝ) ^ m) * (1 / 30 : ℝ) := by
          gcongr
      _ = ((π / 2) ^ 8 / (8! : ℝ)) * ((1 / 30 : ℝ) ^ m * (1 / 30 : ℝ)) := by ring

/-- Finite geometric sum bound: `∑ m ∈ range K, (1 / 30)^m ≤ 30 / 29`. -/
lemma geom_sum_one_div_30_le (K : ℕ) :
    ∑ m ∈ range K, (1 / 30 : ℝ) ^ m ≤ 30 / 29 := by
  rw [geom_sum_eq (by norm_num : (1 / 30 : ℝ) ≠ 1)]
  have hpow : 0 ≤ (1 / 30 : ℝ) ^ K := by positivity
  have heq : ((1 / 30 : ℝ) ^ K - 1) / (1 / 30 - 1) =
      (30 / 29 : ℝ) * (1 - (1 / 30 : ℝ) ^ K) := by ring
  rw [heq]
  linarith

/-- Key numerical bound from page 5:
`∑_{d=1}^n (π^2 / 4)^d * choose n (n - d) * (2*(n-d))! / (2n)! < 0.687` for all `n ≥ 2`. -/
lemma sum_pi_term_lt {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ Icc 1 n, (π ^ 2 / 4) ^ d *
      ((Nat.choose n (n - d) : ℝ) * ((2 * (n - d))! : ℝ) / ((2 * n)! : ℝ)) < 687 / 1000 := by
  have hpi_lt : π < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < π := Real.pi_pos
  -- Split off `d = 1`
  have hsplit1 : Icc 1 n = insert 1 (Icc 2 n) := by
    ext d; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp : (1 : ℕ) ∉ Icc 2 n)]
  have hd1 : (π ^ 2 / 4) ^ 1 *
      ((Nat.choose n (n - 1) : ℝ) * ((2 * (n - 1))! : ℝ) / ((2 * n)! : ℝ)) ≤ π ^ 2 / 24 := by
    have h1 := choose_mul_factorial_div_one hn
    calc
      (π ^ 2 / 4) ^ 1 * ((Nat.choose n (n - 1) : ℝ) * ((2 * (n - 1))! : ℝ) / ((2 * n)! : ℝ))
        ≤ (π ^ 2 / 4) * (1 / 6) := by rw [pow_one]; gcongr
      _ = π ^ 2 / 24 := by ring
  have hd2_le :
      ∑ d ∈ Icc 2 n, (π ^ 2 / 4) ^ d *
        ((Nat.choose n (n - d) : ℝ) * ((2 * (n - d))! : ℝ) / ((2 * n)! : ℝ)) ≤
      ∑ d ∈ Icc 2 n, (π / 2) ^ (2 * d) / ((2 * d)! : ℝ) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hdn : d ≤ n := (mem_Icc.mp hd).2
    have hcomb := choose_mul_factorial_div_le hdn
    have hpow : (π ^ 2 / 4) ^ d = (π / 2) ^ (2 * d) := by
      rw [pow_mul]; congr 1; ring
    rw [hpow]
    calc
      (π / 2) ^ (2 * d) * ((Nat.choose n (n - d) : ℝ) * ((2 * (n - d))! : ℝ) / ((2 * n)! : ℝ))
        ≤ (π / 2) ^ (2 * d) * (1 / ((2 * d)! : ℝ)) := by gcongr
      _ = (π / 2) ^ (2 * d) / ((2 * d)! : ℝ) := by ring
  -- Bound `∑ d ∈ Icc 2 n, (π/2)^(2d)/(2d)!` by splitting `d = 2, 3` and `d ≥ 4`
  have htail_le :
      ∑ d ∈ Icc 2 n, (π / 2) ^ (2 * d) / ((2 * d)! : ℝ) ≤
        (π / 2) ^ 4 / (4! : ℝ) + (π / 2) ^ 6 / (6! : ℝ) +
          ((π / 2) ^ 8 / (8! : ℝ)) * (30 / 29) := by
    have hsub : Icc 2 n ⊆ insert 2 (insert 3 (Icc 4 (max n 4))) := by
      intro d hd; simp only [mem_Icc, mem_insert] at hd ⊢; omega
    have hle1 : ∑ d ∈ Icc 2 n, (π / 2) ^ (2 * d) / ((2 * d)! : ℝ) ≤
        ∑ d ∈ insert 2 (insert 3 (Icc 4 (max n 4))), (π / 2) ^ (2 * d) / ((2 * d)! : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hle1
    have h4 : ∑ d ∈ Icc 4 (max n 4), (π / 2) ^ (2 * d) / ((2 * d)! : ℝ) ≤
        ((π / 2) ^ 8 / (8! : ℝ)) * (30 / 29) := by
      have hshift :
          ∑ d ∈ Icc 4 (max n 4), (π / 2) ^ (2 * d) / ((2 * d)! : ℝ) =
          ∑ m ∈ range (max n 4 - 3), (π / 2) ^ (2 * (m + 4)) / ((2 * (m + 4))! : ℝ) := by
        refine Finset.sum_bij (fun d _ => d - 4) ?_ ?_ ?_ ?_
        · intro d hd; simp only [mem_Icc, mem_range] at hd ⊢; omega
        · intro d1 hd1 d2 hd2 heq; simp only [mem_Icc] at hd1 hd2; omega
        · intro m hm; simp only [mem_range] at hm
          exact ⟨m + 4, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro d hd; simp only [mem_Icc] at hd
          have : d - 4 + 4 = d := by omega
          rw [this]
      rw [hshift]
      calc
        ∑ m ∈ range (max n 4 - 3), (π / 2) ^ (2 * (m + 4)) / ((2 * (m + 4))! : ℝ)
          ≤ ∑ m ∈ range (max n 4 - 3), ((π / 2) ^ 8 / (8! : ℝ)) * (1 / 30 : ℝ) ^ m :=
            Finset.sum_le_sum fun m _ => pi_div_two_even_term_le m
        _ = ((π / 2) ^ 8 / (8! : ℝ)) * ∑ m ∈ range (max n 4 - 3), (1 / 30 : ℝ) ^ m := by
            rw [Finset.mul_sum]
        _ ≤ ((π / 2) ^ 8 / (8! : ℝ)) * (30 / 29) := by
            gcongr; exact geom_sum_one_div_30_le _
    linarith
  have hpi2 : π ^ 2 < 3.1416 ^ 2 := by gcongr
  have hx4 : (π / 2) ^ 4 < (3.1416 / 2 : ℝ) ^ 4 := by gcongr
  have hx6 : (π / 2) ^ 6 < (3.1416 / 2 : ℝ) ^ 6 := by gcongr
  have hx8 : (π / 2) ^ 8 < (3.1416 / 2 : ℝ) ^ 8 := by gcongr
  have hfac4 : (4! : ℝ) = 24 := by norm_num
  have hfac6 : (6! : ℝ) = 720 := by norm_num
  have hfac8 : (8! : ℝ) = 40320 := by norm_num
  rw [hfac4, hfac6, hfac8] at htail_le
  have hnum : (3.1416 : ℝ) ^ 2 / 24 + (3.1416 / 2 : ℝ) ^ 4 / 24 +
      (3.1416 / 2 : ℝ) ^ 6 / 720 + ((3.1416 / 2 : ℝ) ^ 8 / 40320) * (30 / 29) < 687 / 1000 := by
    norm_num
  linarith

/-! ## Equation (14): Upper Bound on `B_n` -/

/-- Upper bound of Equation (14): `B_n < 1.80 * C_n / (2k + 1)^n` for `n ≥ 2, k ≥ 1`. -/
theorem B_lt_180_C_div_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    B k n < (180 / 100 : ℝ) * (C k n / ((2 * k + 1 : ℝ) ^ n)) := by
  have hCn_pos : 0 < C k n := C_pos hk n
  have h2k1_pos : (0 : ℝ) < 2 * k + 1 := two_k_add_one_pos k
  have h2k1_pow_pos : (0 : ℝ) < (2 * k + 1 : ℝ) ^ n := by positivity
  -- Equivalently show `(2k + 1)^n * B_n / C_n < 1.80`
  suffices h : (2 * k + 1 : ℝ) ^ n * B k n / C k n < 180 / 100 by
    rw [div_lt_iff₀ hCn_pos] at h
    rw [mul_div_assoc', lt_div_iff₀ h2k1_pow_pos]
    linarith
  have hrew : (2 * k + 1 : ℝ) ^ n * B k n / C k n =
      1 + ∑ j ∈ range n, (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) * (C k j / C k n) := by
    unfold B
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2k1_pow_pos), one_mul,
      Finset.sum_range_succ, add_div, Finset.sum_div]
    have hlast : (Nat.choose n n : ℝ) * (k : ℝ) ^ (2 * (n - n)) * C k n / C k n = 1 := by
      simp [ne_of_gt hCn_pos]
    rw [hlast, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrew]
  -- Bound `C k j / C k n` for each `j < n`
  have hCj_bound : ∀ j ∈ range n,
      C k j / C k n < (1162 / 1000 : ℝ) * (π / (2 * k + 1 : ℝ)) ^ (2 * (n - j)) *
        (((2 * j)! : ℝ) / ((2 * n)! : ℝ)) := by
    intro j hj
    have hjn : j < n := mem_range.mp hj
    have hCn_eq := C_eq_S_n hk (by omega : 1 ≤ n)
    have hpi_pos : 0 < π := Real.pi_pos
    have hSn_pos : 0 < S_n k n := S_n_pos hk (by omega)
    have hfac_n : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    cases j with
    | zero =>
      rw [C_zero hk, hCn_eq]
      simp only [Nat.sub_zero, mul_zero, Nat.factorial_zero, Nat.cast_one]
      have h4piS : (1 : ℝ) < (4 / π) * S_n k n := by
        have hS := S_n_gt hk (by omega : 1 ≤ n)
        have hpi_lt : π < 3.1416 := Real.pi_lt_d4
        have h4 : (4 / 3.1416 : ℝ) < 4 / π := by gcongr
        calc
          (1 : ℝ) < (4 / 3.1416 : ℝ) * (801 / 1000 : ℝ) := by norm_num
          _ < (4 / π) * S_n k n := by gcongr
      have h1 : 1 / ((4 / π) * ((2 * k + 1 : ℝ) / π) ^ (2 * n) * ((2 * n)! : ℝ) * S_n k n) =
          (1 / ((4 / π) * S_n k n)) * (π / (2 * k + 1 : ℝ)) ^ (2 * n) * (1 / ((2 * n)! : ℝ)) := by
        rw [div_pow, div_pow]
        field_simp [ne_of_gt hpi_pos, ne_of_gt h2k1_pos, ne_of_gt hSn_pos, hfac_n]
      rw [h1]
      have hinv : 1 / ((4 / π) * S_n k n) < 1162 / 1000 := by
        have : 1 / ((4 / π) * S_n k n) < 1 := (div_lt_one (by positivity)).mpr h4piS
        linarith
      gcongr
    | succ j' =>
      have hCj_eq := C_eq_S_n hk (Nat.succ_pos j')
      have hrat := S_n_ratio_lt hk (Nat.succ_pos j') (by omega : 1 ≤ n)
      have hC_ratio : C k (j' + 1) / C k n =
          (π / (2 * k + 1 : ℝ)) ^ (2 * (n - (j' + 1))) *
            (((2 * (j' + 1))! : ℝ) / ((2 * n)! : ℝ)) * (S_n k (j' + 1) / S_n k n) := by
        rw [hCj_eq, hCn_eq]
        have hpow_split : ((2 * k + 1 : ℝ) / π) ^ (2 * n) =
            ((2 * k + 1 : ℝ) / π) ^ (2 * (j' + 1)) *
            ((2 * k + 1 : ℝ) / π) ^ (2 * (n - (j' + 1))) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_split]
        simp only [div_pow]
        have hpow_ne : ((2 * k + 1 : ℝ) / π) ^ (2 * (j' + 1)) ≠ 0 := by positivity
        field_simp [ne_of_gt hpi_pos, ne_of_gt h2k1_pos, ne_of_gt hSn_pos, hfac_n, hpow_ne]
      rw [hC_ratio]
      calc
        (π / (2 * k + 1 : ℝ)) ^ (2 * (n - (j' + 1))) *
            (((2 * (j' + 1))! : ℝ) / ((2 * n)! : ℝ)) * (S_n k (j' + 1) / S_n k n)
          < (π / (2 * k + 1 : ℝ)) ^ (2 * (n - (j' + 1))) *
            (((2 * (j' + 1))! : ℝ) / ((2 * n)! : ℝ)) * (1162 / 1000 : ℝ) := by gcongr
        _ = (1162 / 1000 : ℝ) * (π / (2 * k + 1 : ℝ)) ^ (2 * (n - (j' + 1))) *
            (((2 * (j' + 1))! : ℝ) / ((2 * n)! : ℝ)) := by ring
  -- Bound each term using `k / (2k + 1) < 1/2` and reindex `d = n - j`
  have hsum_le :
      ∑ j ∈ range n, (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) * (C k j / C k n) ≤
      (1162 / 1000 : ℝ) * ∑ d ∈ Icc 1 n, (π ^ 2 / 4) ^ d *
        ((Nat.choose n (n - d) : ℝ) * ((2 * (n - d))! : ℝ) / ((2 * n)! : ℝ)) := by
    rw [Finset.mul_sum]
    have hreindex :
        ∑ d ∈ Icc 1 n, (1162 / 1000 : ℝ) * ((π ^ 2 / 4) ^ d *
          ((Nat.choose n (n - d) : ℝ) * ((2 * (n - d))! : ℝ) / ((2 * n)! : ℝ))) =
        ∑ j ∈ range n, (1162 / 1000 : ℝ) * ((π ^ 2 / 4) ^ (n - j) *
          ((Nat.choose n j : ℝ) * ((2 * j)! : ℝ) / ((2 * n)! : ℝ))) := by
      refine Finset.sum_bij (fun d _ => n - d) ?_ ?_ ?_ ?_
      · intro d hd; simp only [mem_Icc, mem_range] at hd ⊢; omega
      · intro d1 hd1 d2 hd2 heq; simp only [mem_Icc] at hd1 hd2; omega
      · intro j hj; simp only [mem_range] at hj
        exact ⟨n - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd; simp only [mem_Icc] at hd
        have : n - (n - d) = d := by omega
        rw [this]
    rw [hreindex]
    refine Finset.sum_le_sum fun j hj => ?_
    have hCj := le_of_lt (hCj_bound j hj)
    have hratio_k : (k : ℝ) / (2 * k + 1 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2k1_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hpow_k : ((k : ℝ) ^ (2 * (n - j))) * (π / (2 * k + 1 : ℝ)) ^ (2 * (n - j)) ≤
        (π ^ 2 / 4) ^ (n - j) := by
      have heq : (k : ℝ) ^ (2 * (n - j)) * (π / (2 * k + 1 : ℝ)) ^ (2 * (n - j)) =
          (π * ((k : ℝ) / (2 * k + 1 : ℝ))) ^ (2 * (n - j)) := by
        rw [← mul_pow]; congr 1; ring
      rw [heq]
      have hle : π * ((k : ℝ) / (2 * k + 1 : ℝ)) ≤ π / 2 := by
        calc
          π * ((k : ℝ) / (2 * k + 1 : ℝ)) ≤ π * (1 / 2) := by gcongr
          _ = π / 2 := by ring
      calc
        (π * ((k : ℝ) / (2 * k + 1 : ℝ))) ^ (2 * (n - j))
          ≤ (π / 2) ^ (2 * (n - j)) := by gcongr
        _ = (π ^ 2 / 4) ^ (n - j) := by rw [pow_mul]; congr 1; ring
    calc
      (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) * (C k j / C k n)
        ≤ (Nat.choose n j : ℝ) * (k : ℝ) ^ (2 * (n - j)) *
            ((1162 / 1000 : ℝ) * (π / (2 * k + 1 : ℝ)) ^ (2 * (n - j)) *
              (((2 * j)! : ℝ) / ((2 * n)! : ℝ))) := by gcongr
      _ = (1162 / 1000 : ℝ) *
            ((k : ℝ) ^ (2 * (n - j)) * (π / (2 * k + 1 : ℝ)) ^ (2 * (n - j))) *
            ((Nat.choose n j : ℝ) * ((2 * j)! : ℝ) / ((2 * n)! : ℝ)) := by ring
      _ ≤ (1162 / 1000 : ℝ) * (π ^ 2 / 4) ^ (n - j) *
            ((Nat.choose n j : ℝ) * ((2 * j)! : ℝ) / ((2 * n)! : ℝ)) := by gcongr
      _ = (1162 / 1000 : ℝ) * ((π ^ 2 / 4) ^ (n - j) *
            ((Nat.choose n j : ℝ) * ((2 * j)! : ℝ) / ((2 * n)! : ℝ))) := by ring
  have hlt := sum_pi_term_lt hn
  linarith

/-! ## **Lemma 3** -/

/-- **Lemma 3**: For all integers `k ≥ 1` and `m ≥ 2`,
`B_m / B_{m-1} > m * (m - 1) / 2`. -/
theorem lemma_3 {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    B k m / B k (m - 1) > (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  by_cases hm2 : m = 2
  · subst hm2
    simpa using lemma_3_two hk
  · have hm3 : 3 ≤ m := by omega
    have hBm_gt : C k m / ((2 * k + 1 : ℝ) ^ m) < B k m := B_gt_C_div_pow hk (by omega)
    have hBm1_lt : B k (m - 1) < (180 / 100 : ℝ) * (C k (m - 1) / ((2 * k + 1 : ℝ) ^ (m - 1))) :=
      B_lt_180_C_div_pow hk (by omega)
    have hBm1_pos : 0 < B k (m - 1) := B_pos hk (m - 1)
    have hCm1_pos : 0 < C k (m - 1) := C_pos hk (m - 1)
    have h2k1_pos : (0 : ℝ) < 2 * k + 1 := two_k_add_one_pos k
    have hstep1 :
        (100 / 180 : ℝ) * (C k m / ((2 * k + 1 : ℝ) * C k (m - 1))) <
          B k m / B k (m - 1) := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) hBm1_pos]
      have hpow : (2 * k + 1 : ℝ) ^ m = (2 * k + 1 : ℝ) * (2 * k + 1 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have h1 : (100 / 180 : ℝ) * (C k m / ((2 * k + 1 : ℝ) ^ m)) * B k (m - 1) <
          (100 / 180 : ℝ) * B k m *
            ((180 / 100 : ℝ) * (C k (m - 1) / ((2 * k + 1 : ℝ) ^ (m - 1)))) := by
        have hleft : (100 / 180 : ℝ) * (C k m / ((2 * k + 1 : ℝ) ^ m)) <
            (100 / 180 : ℝ) * B k m := by gcongr
        have hright : B k (m - 1) <
            (180 / 100 : ℝ) * (C k (m - 1) / ((2 * k + 1 : ℝ) ^ (m - 1))) := hBm1_lt
        have hCm_pos : 0 < C k m := C_pos hk m
        exact mul_lt_mul'' hleft hright (by positivity) (le_of_lt hBm1_pos)
      have h2 : C k m * B k (m - 1) <
          (180 / 100 : ℝ) * (2 * k + 1 : ℝ) * C k (m - 1) * B k m := by
        rw [hpow] at h1
        have hpos_pow : (0 : ℝ) < (2 * k + 1 : ℝ) ^ (m - 1) := by positivity
        have hmul := mul_lt_mul_of_pos_right h1
          (by positivity : (0 : ℝ) < (180 / 100 : ℝ) * (2 * k + 1 : ℝ) * (2 * k + 1 : ℝ) ^ (m - 1))
        field_simp [ne_of_gt h2k1_pos, ne_of_gt hpos_pow] at hmul
        linarith
      linarith
    -- Simplify `C_m / ((2k+1) * C_{m-1})` using Equation (10)
    have hCm_eq := C_eq_S_n hk (by omega : 1 ≤ m)
    have hCm1_eq := C_eq_S_n hk (by omega : 1 ≤ m - 1)
    have hpi_pos : 0 < π := Real.pi_pos
    have hSm1_pos : 0 < S_n k (m - 1) := S_n_pos hk (by omega)
    have hfac_ratio : ((2 * m)! : ℝ) =
        (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) * ((2 * (m - 1))! : ℝ) := by
      have h1 : 2 * m = (2 * (m - 1)) + 2 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast
      rw [hm1_cast]
      ring
    have hpow_ratio : ((2 * k + 1 : ℝ) / π) ^ (2 * m) =
        ((2 * k + 1 : ℝ) / π) ^ (2 * (m - 1)) * ((2 * k + 1 : ℝ) / π) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hC_simp : C k m / ((2 * k + 1 : ℝ) * C k (m - 1)) =
        ((2 * k + 1 : ℝ) / π ^ 2) * (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) *
          (S_n k m / S_n k (m - 1)) := by
      rw [hCm_eq, hCm1_eq, hfac_ratio, hpow_ratio]
      have hfac_ne : ((2 * (m - 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow_ne : ((2 * k + 1 : ℝ) / π) ^ (2 * (m - 1)) ≠ 0 := by positivity
      field_simp [ne_of_gt hpi_pos, ne_of_gt h2k1_pos, ne_of_gt hSm1_pos, hfac_ne, hpow_ne]
    rw [hC_simp] at hstep1
    have h2k1_ge3 : (3 : ℝ) ≤ 2 * k + 1 := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      linarith
    have hSrat := S_n_ratio_gt hk (by omega : 1 ≤ m) (by omega : 1 ≤ m - 1)
    have hpi_lt : π < 3.1416 := Real.pi_lt_d4
    have hm_cast : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have h2m1_gt : 2 * ((m : ℝ) - 1) < 2 * (m : ℝ) - 1 := by linarith
    have hmid :
        (m : ℝ) * ((m : ℝ) - 1) / 2 <
          (100 / 180 : ℝ) * (((2 * k + 1 : ℝ) / π ^ 2) *
            (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) * (S_n k m / S_n k (m - 1))) := by
      have hconst : (1 : ℝ) < (100 / 180 : ℝ) * (3 / (3.1416 : ℝ) ^ 2) * 8 * (860 / 1000 : ℝ) := by
        norm_num
      have hpi2 : (3 : ℝ) / (3.1416 : ℝ) ^ 2 < (2 * k + 1 : ℝ) / π ^ 2 := by
        calc
          (3 : ℝ) / (3.1416 : ℝ) ^ 2 < 3 / π ^ 2 := by gcongr
          _ ≤ (2 * k + 1 : ℝ) / π ^ 2 := by gcongr
      have hprod1 : (3 : ℝ) / (3.1416 : ℝ) ^ 2 * (2 * (m : ℝ) * (2 * ((m : ℝ) - 1))) <
          ((2 * k + 1 : ℝ) / π ^ 2) * (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) := by
        have hpos1 : 0 < 2 * (m : ℝ) * (2 * ((m : ℝ) - 1)) := by nlinarith
        have hlt2 : 2 * (m : ℝ) * (2 * ((m : ℝ) - 1)) < 2 * (m : ℝ) * (2 * (m : ℝ) - 1) := by
          nlinarith
        exact mul_lt_mul'' hpi2 hlt2 (by positivity) (le_of_lt hpos1)
      have hprod2 :
          (3 : ℝ) / (3.1416 : ℝ) ^ 2 * (2 * (m : ℝ) * (2 * ((m : ℝ) - 1))) * (860 / 1000 : ℝ) <
          ((2 * k + 1 : ℝ) / π ^ 2) * (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) *
            (S_n k m / S_n k (m - 1)) := by
        exact mul_lt_mul'' hprod1 hSrat (by nlinarith) (by norm_num)
      have hfinal : (m : ℝ) * ((m : ℝ) - 1) / 2 <
          (100 / 180 : ℝ) *
            ((3 : ℝ) / (3.1416 : ℝ) ^ 2 * (2 * (m : ℝ) * (2 * ((m : ℝ) - 1))) *
              (860 / 1000 : ℝ)) := by
        have hmpos : 0 < (m : ℝ) * ((m : ℝ) - 1) / 2 := by nlinarith
        have heq : (100 / 180 : ℝ) *
            ((3 : ℝ) / (3.1416 : ℝ) ^ 2 * (2 * (m : ℝ) * (2 * ((m : ℝ) - 1))) *
              (860 / 1000 : ℝ)) =
            ((100 / 180 : ℝ) * (3 / (3.1416 : ℝ) ^ 2) * 8 * (860 / 1000 : ℝ)) *
              ((m : ℝ) * ((m : ℝ) - 1) / 2) := by ring
        rw [heq]
        nlinarith
      linarith
    exact lt_trans hmid hstep1

end Conjecture413
