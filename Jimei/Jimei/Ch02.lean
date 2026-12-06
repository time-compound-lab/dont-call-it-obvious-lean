import Mathlib

/-! 第2章　「ならば」「すべて」「ある」 -/

namespace Ch02

-- 2.2 「ならば」
example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) :
    P → R := by
  intro hp
  apply hqr
  apply hpq
  exact hp

-- 2.3 「かつ」
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp
  · exact hq

example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩

-- 2.3 「または」
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  · right
    exact hp
  · left
    exact hq

-- 2.4 「すべて」と「ある」
theorem exists_bigger : ∀ n : ℕ, ∃ m, n < m := by
  intro n
  use n + 1
  omega

-- 2.5 順番を入れ替えると
theorem no_biggest : ¬ ∃ m : ℕ, ∀ n, n < m := by
  intro h
  obtain ⟨m, hm⟩ := h
  have hmm := hm m
  omega

-- 2.6 by を書く証明と、書かない証明
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q :=
  ⟨hp, hq⟩

example : 2 + 3 = 5 :=
  rfl

example : ∃ m : ℕ, 3 < m :=
  ⟨5, by norm_num⟩

example (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=
  ⟨h.2, h.1⟩

end Ch02
