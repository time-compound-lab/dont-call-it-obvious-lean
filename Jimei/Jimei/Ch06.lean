import Mathlib

/-! 第6章　n² が偶数なら n は偶数 -/

namespace Ch06

-- 6.2 偶数と奇数の定義を確かめる
example : Even 10 := ⟨5, rfl⟩
example : Odd 7 := ⟨3, rfl⟩

-- 6.3 奇数の2乗は奇数
theorem odd_sq (n : ℕ) (h : Odd n) : Odd (n ^ 2) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k ^ 2 + 2 * k, by ring⟩

-- 6.4 対偶をとる
theorem even_of_even_sq (n : ℕ) (h : Even (n ^ 2)) :
    Even n := by
  contrapose! h
  rw [Nat.not_even_iff_odd] at h ⊢
  exact odd_sq n h

-- 6.5 「偶数でない」と「奇数」は同じか（自分の手で）
theorem my_not_even_iff_odd (n : ℕ) :
    ¬ Even n ↔ Odd n := by
  constructor
  · intro h
    have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · exfalso
      exact h ⟨n / 2, by omega⟩
    · exact ⟨n / 2, by omega⟩
  · rintro ⟨m, hm⟩ ⟨r, hr⟩
    omega

-- 6.6 Mathlib の定理と照らし合わせる
example (n : ℕ) (h : Even (n ^ 2)) : Even n :=
  (Nat.even_pow.mp h).1

end Ch06
