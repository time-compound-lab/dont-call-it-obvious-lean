import Mathlib

/-! 第11章　鳩の巣原理 -/

namespace Ch11

-- 11.2 小さな場合は総当たりで確かめる
example : ∀ f : Fin 3 → Fin 2,
    ¬ Function.Injective f := by
  decide

-- 11.3 一般の場合：n + 1 羽を n 個の巣へ
theorem pigeonhole (n : ℕ) (f : Fin (n + 1) → Fin n) :
    ¬ Function.Injective f := by
  intro hf
  have h := Fintype.card_le_of_injective f hf
  simp at h

-- 11.5 自分の手で証明する
theorem shrink (n : ℕ) (f : Fin (n + 2) → Fin (n + 1))
    (hf : Function.Injective f) :
    ∃ g : Fin (n + 1) → Fin n,
      Function.Injective g := by
  -- 最後の鳩が入った巣と、最後の巣を入れ替える
  let s := Equiv.swap (f (Fin.last (n + 1)))
    (Fin.last n)
  -- ほかの鳩は、最後の巣に入らない
  have hs : ∀ i : Fin (n + 1),
      s (f i.castSucc) ≠ Fin.last n := by
    intro i h
    have h1 : s (f i.castSucc)
        = s (f (Fin.last (n + 1))) := by
      simp [s, h]
    have h2 := hf (s.injective h1)
    exact (Fin.castSucc_lt_last i).ne h2
  -- 最後の鳩と最後の巣を取りのぞく
  refine
    ⟨fun i ↦ (s (f i.castSucc)).castPred (hs i), ?_⟩
  intro i j hij
  have h3 : s (f i.castSucc) = s (f j.castSucc) := by
    simpa using hij
  exact Fin.castSucc_injective _ (hf (s.injective h3))

theorem pigeonhole' (n : ℕ) :
    ∀ f : Fin (n + 1) → Fin n,
      ¬ Function.Injective f := by
  induction n with
  | zero =>
    intro f _
    exact (f 0).elim0
  | succ n ih =>
    intro f hf
    obtain ⟨g, hg⟩ := shrink n f hf
    exact ih g hg

-- 11.6 誕生月が同じ二人
example (f : Fin 13 → Fin 12) :
    ∃ x y, x ≠ y ∧ f x = f y :=
  Fintype.exists_ne_map_eq_of_card_lt f (by simp)

end Ch11
