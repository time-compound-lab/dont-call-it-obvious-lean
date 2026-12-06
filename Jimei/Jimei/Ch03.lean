import Mathlib

/-! 第3章　背理法は使ってよいのか -/

namespace Ch03

-- 3.1 否定とは「矛盾を導く関数」
example (P : Prop) : ¬ (P ∧ ¬ P) := by
  intro h
  obtain ⟨hp, hnp⟩ := h
  exact hnp hp

-- 3.2 本物の背理法
example (P : Prop) (h : ¬ ¬ P) : P := by
  by_contra hn
  exact h hn

-- 3.3 ド・モルガンの法則（排中律なしで言える向き）
example (P Q : Prop) (h : ¬ (P ∨ Q)) : ¬ P ∧ ¬ Q := by
  constructor
  · intro hp
    exact h (Or.inl hp)
  · intro hq
    exact h (Or.inr hq)

-- 3.3 ド・モルガンの法則（排中律が要る向き）
example (P Q : Prop) (h : ¬ (P ∧ Q)) : ¬ P ∨ ¬ Q := by
  by_cases hp : P
  · right
    intro hq
    exact h ⟨hp, hq⟩
  · left
    exact hp

-- 3.4 証拠の分からない存在証明
theorem irrational_pow_irrational :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧
      ∃ q : ℚ, (q : ℝ) = a ^ b := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = √2 ^ √2
  · exact ⟨√2, √2, irrational_sqrt_two,
      irrational_sqrt_two, h⟩
  · refine ⟨√2 ^ √2, √2, h, irrational_sqrt_two,
      2, ?_⟩
    rw [← Real.rpow_mul (Real.sqrt_nonneg 2),
      Real.mul_self_sqrt (by norm_num)]
    norm_num

end Ch03
