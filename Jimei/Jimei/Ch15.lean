import Mathlib

/-! 第15章　1/n は 0 に収束する -/

namespace Ch15

-- 15.3 ε-N 論法で手で証明する
theorem one_div_tendsto :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      |(1 : ℝ) / n - 0| < ε := by
  intro ε hε
  -- アルキメデスの性質：1/ε より大きい自然数 N がある
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNpos : (0 : ℝ) < N :=
    lt_trans (by positivity) hN
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hNpos hn'
  rw [sub_zero, abs_of_pos (by positivity),
    div_lt_iff₀ hnpos]
  have h1 : 1 / ε < n := lt_of_lt_of_le hN hn'
  rw [div_lt_iff₀ hε] at h1
  linarith

-- 15.4 0 で割ったら
example : (1 : ℝ) / 0 = 0 := by simp

-- 15.5 Mathlib の定理と照らし合わせる
open Filter Topology

example : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n)
    atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

example : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n)
    atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := one_div_tendsto ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact hN n hn

end Ch15
