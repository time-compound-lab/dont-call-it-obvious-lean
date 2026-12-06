import Mathlib

/-! 第5章　奇数を足すと平方数になる -/

namespace Ch05

-- 5.2 和の記号 ∑ を使う
example : ∑ i ∈ Finset.range 5, (2 * i + 1) = 25 := by
  decide

-- 5.3 帰納法で証明する
theorem sum_odd (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

-- 5.5 不等式の帰納法
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

end Ch05
