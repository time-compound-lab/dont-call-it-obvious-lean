import Mathlib

/-! 第14章　0.999… = 1 -/

namespace Ch14

-- 14.3 部分和 0.9, 0.99, 0.999, …
theorem partial_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, (9 : ℝ) / 10 ^ (i + 1)
      = 1 - 1 / 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

-- 14.3 どの部分和も 1 より小さい
theorem partial_sum_lt_one (n : ℕ) :
    ∑ i ∈ Finset.range n, (9 : ℝ) / 10 ^ (i + 1)
      < 1 := by
  rw [partial_sum]
  have : (0 : ℝ) < 1 / 10 ^ n := by positivity
  linarith

-- 14.4 部分和は 1 に近づく
open Filter Topology

theorem partial_sum_tendsto :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / 10 ^ n)
      atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 10) ^ n)
      atTop (𝓝 0) := by
    norm_num
  have h' := h.const_sub 1
  simpa [one_div, inv_pow] using h'

example (L : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / 10 ^ n)
      atTop (𝓝 L)) : L = 1 :=
  tendsto_nhds_unique h partial_sum_tendsto

-- 14.5 無限和として 0.999… = 1
theorem nines :
    ∑' i : ℕ, (9 : ℝ) / 10 ^ (i + 1) = 1 := by
  have h : ∀ i : ℕ,
      (9 : ℝ) / 10 ^ (i + 1)
        = 9 / 10 * (1 / 10) ^ i := by
    intro i
    rw [one_div_pow, pow_succ]
    field_simp
  simp_rw [h]
  rw [tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num)
      (by norm_num)]
  norm_num

-- 14.5 収束しない和は 0 と約束されている
example : ∑' _i : ℕ, (1 : ℝ) = 0 := by
  simp [tsum_const, Nat.card_eq_zero_of_infinite]

example : ∑' i : ℕ, (9 : ℝ) / 10 ^ (i + 1) = 1 := by
  apply HasSum.tsum_eq
  rw [
    hasSum_iff_tendsto_nat_of_nonneg
      (fun i ↦ by positivity)]
  simp only [partial_sum]
  exact partial_sum_tendsto

end Ch14
