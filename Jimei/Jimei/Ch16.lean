import Mathlib
import Jimei.Ch02
import Jimei.Ch03
import Jimei.Ch04
import Jimei.Ch07
import Jimei.Ch12
import Jimei.Ch13

/-! 第16章　「自明」の正体 -/

namespace Ch16

-- 16.2 計算で片づく「自明」
example : (2 : ℕ) ^ 10 = 1024 := by decide
example : Nat.Prime 97 := by norm_num

-- 16.3 書き換えで片づく「自明」
example (n : ℕ) : 0 + n * 1 = n := by simp

-- simp? が使った定理を教えてくれる
example (n : ℕ) : 0 + n * 1 = n := by
  simp only [mul_one, zero_add]

-- 16.4 式の計算で片づく「自明」
example (a b : ℝ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

-- 16.5 不等式で片づく「自明」
example (x y : ℕ) (h : x < y) : x + 1 ≤ y := by omega

example (x y : ℝ) (h1 : x < y) (h2 : y < 3) :
    x < 3 := by
  linarith

example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b + a ^ 2 := by
  positivity

-- omega では無理だが nlinarith なら通る
example (x y : ℕ) (h : x ≤ y) : x * x ≤ y * y := by
  nlinarith

-- 16.7 排中律を使わない床屋の逆説
theorem barber' {α : Type} (mem : α → α → Prop) :
    ¬ ∃ R, ∀ x, mem x R ↔ ¬ mem x x := by
  rintro ⟨R, hR⟩
  exact iff_not_self (hR R)

#print axioms barber'

-- 章末のコラム：show_term で
-- タクティクが組み立てた証明を見る
example (n : ℕ) : 0 + n * 1 = n := by
  show_term simp

-- show_term ring は 200 行を超える証明を出す
-- （34 種類の内部の定理）
example (a b : ℕ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  show_term ring

-- 16.8
theorem huge (n : ℕ) (h : n < 0) : n = 2099 := by
  omega

end Ch16

-- 16.7 証明が何に頼っているか
#print axioms Ch04.two_mul_sumTo
#print axioms Ch02.exists_bigger
#print axioms Ch12.cantor
#print axioms Ch13.barber
#print axioms Ch16.barber'
#print axioms Ch03.irrational_pow_irrational
#print axioms Ch07.sqrt_two_irrational
