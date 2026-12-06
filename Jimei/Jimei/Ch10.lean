import Mathlib

/-! 第10章　$f(A \cap B) = f(A) \cap f(B)$ は正しいか -/

namespace Ch10

-- 10.1 集合の等式は「⊆ を両方向」
example (A B : Set ℕ) : A ∩ B = B ∩ A := by
  ext x
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩

-- 10.2 像の定義
example (f : ℕ → ℕ) (A : Set ℕ) (y : ℕ) :
    y ∈ f '' A ↔ ∃ x ∈ A, f x = y := by
  rfl

-- 10.3 ⊆ の向きは成り立つ
theorem image_inter_sub (f : ℕ → ℕ) (A B : Set ℕ) :
    f '' (A ∩ B) ⊆ f '' A ∩ f '' B := by
  intro y hy
  obtain ⟨x, hx, hfx⟩ := hy
  exact ⟨⟨x, hx.1, hfx⟩, ⟨x, hx.2, hfx⟩⟩

-- 10.5 反例：f(x) = x²、A = {1}、B = {-1}
def square (x : ℤ) : ℤ := x ^ 2

example : ¬ (square '' {1} ∩ square '' {-1}
    ⊆ square '' ({1} ∩ {-1})) := by
  intro h
  have h1 : 1 ∈ square '' {1} ∩ square '' {-1} := by
    simp [square]
  obtain ⟨x, hx, -⟩ := h h1
  simp at hx

-- 10.6 単射なら等号
theorem inter_image_sub (f : ℕ → ℕ)
    (hf : Function.Injective f) (A B : Set ℕ) :
    f '' A ∩ f '' B ⊆ f '' (A ∩ B) := by
  intro y hy
  obtain ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩ := hy
  have h : x₁ = x₂ := hf (h₁.trans h₂.symm)
  rw [← h] at hx₂
  exact ⟨x₁, ⟨hx₁, hx₂⟩, h₁⟩

-- 10.6 Mathlib の定理と照らし合わせる
example (f : ℕ → ℕ) (hf : Function.Injective f)
    (A B : Set ℕ) : f '' (A ∩ B) = f '' A ∩ f '' B :=
  Set.image_inter hf

-- 10.7 逆像は定義を展開するだけ
example (f : ℕ → ℕ) (C D : Set ℕ) :
    f ⁻¹' (C ∩ D) = f ⁻¹' C ∩ f ⁻¹' D := by
  rfl

end Ch10
