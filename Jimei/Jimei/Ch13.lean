import Mathlib

/-! 第13章　ラッセルの逆説は Lean で書けない -/

namespace Ch13

-- 13.3 「自分を含まないもの全体」を持つ R はない
theorem barber {α : Type} (mem : α → α → Prop) :
    ¬ ∃ R, ∀ x, mem x R ↔ ¬ mem x x := by
  rintro ⟨R, hR⟩
  have h := hR R
  by_cases hRR : mem R R
  · exact (h.mp hRR) hRR
  · exact hRR (h.mpr hRR)

-- 13.4 素朴な内包原理を仮定すると矛盾する
theorem naive_comprehension {α : Type}
    (mem : α → α → Prop)
    (comp : ∀ P : α → Prop, ∃ S, ∀ x, mem x S ↔ P x) :
    False := by
  obtain ⟨R, hR⟩ := comp (fun x ↦ ¬ mem x x)
  exact barber mem ⟨R, hR⟩

end Ch13
