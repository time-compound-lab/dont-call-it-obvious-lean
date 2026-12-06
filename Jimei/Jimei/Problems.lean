import Mathlib

/-! 練習問題（sorry 入りの問題文）と、
   第16章の sorry の例。本文のブロックと同じ文面を置き、
   checkblocks.py が突き合わせる。
   答えは Exercises.lean。
   警告 declaration uses 'sorry' だけが出る。 -/

namespace P01
example : 25 * 4 = 100 := by
  sorry
end P01

namespace P02
example (n : ℕ) (h : n = 7) : n + 3 = 10 := by
  sorry
end P02

namespace P03
example (P Q R : Prop) (h : P ∧ Q) (hqr : Q → R) :
    P ∧ R := by
  sorry
end P03

namespace P04
example : ∀ n : ℕ, ∃ m, n + 1 < m := by
  sorry
end P04

namespace P05
example (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) :
    ¬ P := by
  sorry
end P05

namespace P06
example (P : Prop) : ¬ ¬ (P ∨ ¬ P) := by
  sorry
end P06

namespace P07
def twice : ℕ → ℕ
  | 0 => 0
  | n + 1 => twice n + 2

example (n : ℕ) : twice n = 2 * n := by
  sorry
end P07

namespace P08
def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

example (n : ℕ) : sumTo n ≤ sumTo (n + 1) := by
  sorry
end P08

namespace P09
example (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * i + 2)
      = n * (n + 1) := by
  sorry
end P09

namespace P10
example (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  sorry
end P10

namespace P11
example (n : ℕ) (h : Even n) : Even (n ^ 2) := by
  sorry
end P11

namespace P12
example (m n : ℕ) (hm : Odd m) (hn : Odd n) :
    Even (m + n) := by
  sorry
end P12

namespace P13
example (key : ∀ a b : ℕ, 0 < b → a ^ 2 ≠ 2 * b ^ 2)
    (a b : ℕ) (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  sorry
end P13

namespace P14
example (key : ∀ a b : ℕ, 0 < b → a ^ 2 ≠ 2 * b ^ 2)
    (a b : ℕ) (hb : 0 < b) : a ^ 2 ≠ 8 * b ^ 2 := by
  sorry
end P14

namespace P15
example (p n : ℕ) (hp : p.Prime) (h : p ∣ n) :
    ¬ p ∣ n + 1 := by
  sorry
end P15

namespace P16
example (n : ℕ) : ∃ p, n < p ∧ p.Prime := by
  sorry
end P16

namespace P17
def halve (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else 1 + halve (n / 2)
termination_by n
decreasing_by
  sorry
end P17

namespace P18
def myGcd (a b : ℕ) : ℕ :=
  if b = 0 then a else myGcd b (a % b)
termination_by b
decreasing_by
  apply Nat.mod_lt
  omega

example (a : ℕ) : myGcd a 0 = a := by
  sorry
end P18

namespace P19
example (f : ℕ → ℕ) (A B : Set ℕ) :
    f '' A ∩ f '' B ⊆ f '' (A ∩ B) := by
  intro y hy
  obtain ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩ := hy
  sorry
end P19

namespace P20
example (A B : Set ℕ) : A ∩ B ⊆ A ∪ B := by
  sorry
end P20

namespace P21
example (f : ℕ → ℕ) (A B : Set ℕ) (h : A ⊆ B) :
    f '' A ⊆ f '' B := by
  sorry
end P21

namespace P22
example (f : Fin 5 → Fin 4) :
    ∃ x y, x ≠ y ∧ f x = f y :=
  sorry
end P22

namespace P23
example (f : Fin 5 → Fin 4)
    (h : ∃ x y, x ≠ y ∧ f x = f y) :
    ¬ Function.Injective f := by
  sorry
end P23

namespace P24
example :
    ¬ ∃ f : ℕ → Set ℕ, Function.Surjective f := by
  sorry
end P24

namespace P25
example (f : ℕ → Set ℕ) : ∃ s, ∀ n, f n ≠ s := by
  sorry
end P25

namespace P26
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  sorry
end P26

namespace P27
example {α : Type} (likes : α → α → Prop) :
    ¬ ∃ y, ∀ x, likes y x ↔ ¬ likes x x := by
  sorry
end P27

namespace P28
example (n : ℕ) :
    (1 : ℝ) - 1 / 10 ^ n < 1 - 1 / 10 ^ (n + 1) := by
  sorry
end P28

namespace P29
example (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / 2 ^ (i + 1)
      = 1 - 1 / 2 ^ n := by
  sorry
end P29

namespace P30
example : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |(3 : ℝ) - 3| < ε := by
  sorry
end P30

namespace P31
example : ∃ N : ℕ, ∀ n ≥ N, (1 : ℝ) / n < 1 / 10 := by
  sorry
end P31

namespace P32
theorem not_yet : 1 + 1 = 3 := by
  sorry

#print axioms not_yet
end P32

namespace P33
example (a b : ℝ) :
    (a + b) ^ 2 - (a - b) ^ 2 = 4 * a * b := by
  sorry
end P33

namespace P34
example (x : ℕ) (h : 3 < x) : 10 < 4 * x - 1 := by
  sorry

example (x y : ℝ) (h1 : 0 < x) (h2 : x < y) :
    x / 2 < y := by
  sorry

theorem prime_2027 : Nat.Prime 2027 := by
  sorry
end P34
