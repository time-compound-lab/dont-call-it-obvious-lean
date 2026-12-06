import Mathlib

/-! 第7章　√2 は無理数である -/

namespace Ch07

-- 7.3 a² = 2b² には正の解がない（無限降下法）
theorem sq_ne_two_mul_sq (a b : ℕ) (hb : 0 < b) :
    a ^ 2 ≠ 2 * b ^ 2 := by
  induction b using Nat.strong_induction_on
    generalizing a with
  | _ b ih =>
    intro h
    -- a² が偶数なので a も偶数
    have ha : Even a := by
      have h2 : Even (a ^ 2) :=
        ⟨b ^ 2, by rw [h]; ring⟩
      exact (Nat.even_pow.mp h2).1
    obtain ⟨c, rfl⟩ := ha
    -- (c + c)² = 2b² から b² = 2c²
    have hc : b ^ 2 = 2 * c ^ 2 := by nlinarith
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0
        simp at hc
        omega
      · exact h0
    have hcb : c < b := by nlinarith
    exact ih c hcb b hc0 hc

-- 7.5 実数の世界へ持ち上げる
theorem sqrt_two_irrational : Irrational (√2) := by
  rintro ⟨q, hq⟩
  have hsq : (q : ℝ) ^ 2 = 2 := by
    rw [hq]
    exact Real.sq_sqrt (by norm_num)
  have hq2 : q ^ 2 = 2 := by exact_mod_cast hsq
  -- q を 分子 / 分母 に分ける
  rw [← Rat.num_div_den q, div_pow,
    div_eq_iff (by positivity)] at hq2
  have key : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hq2
  have h' : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have := congrArg Int.natAbs key
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  exact sq_ne_two_mul_sq _ _ q.den_pos h'

-- 7.6 Mathlib の定理と照らし合わせる
example : Irrational (√2) := irrational_sqrt_two

end Ch07
