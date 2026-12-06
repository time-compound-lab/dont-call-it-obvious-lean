import Mathlib

/-! 第12章　カントールの定理 -/

namespace Ch12

-- 12.2 ℕ は Set ℕ に単射で埋めこめる
example :
    Function.Injective (fun n : ℕ ↦ ({n} : Set ℕ)) :=
  Set.singleton_injective

-- 12.3 どんな f : α → Set α も全射ではない
theorem cantor {α : Type} (f : α → Set α) :
    ¬ Function.Surjective f := by
  intro hf
  -- 対角線の集合 D = {x | x ∉ f x} の持ち主 d
  obtain ⟨d, hd⟩ := hf {x | x ∉ f x}
  have h : d ∈ f d ↔ d ∉ f d := by
    constructor
    · intro h1
      rw [hd] at h1
      exact h1
    · intro h2
      rw [hd]
      exact h2
  exact iff_not_self h

-- 12.5 Mathlib の定理と照らし合わせる
example {α : Type} (f : α → Set α) :
    ¬ Function.Surjective f :=
  Function.cantor_surjective f

end Ch12
