import Mathlib

/-! 練習問題の答え（付録C） -/

namespace Ex01
example : 25 * 4 = 100 := by
  norm_num
example (n : ℕ) (h : n = 7) : n + 3 = 10 := by
  rw [h]
end Ex01

namespace Ex02
example (P Q R : Prop) (h : P ∧ Q) (hqr : Q → R) :
    P ∧ R := by
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hp
  · apply hqr
    exact hq
example : ∀ n : ℕ, ∃ m, n + 1 < m := by
  intro n
  use n + 2
  omega
end Ex02

namespace Ex03
example (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) :
    ¬ P := by
  intro hp
  exact hnq (hpq hp)
example (P : Prop) : ¬ ¬ (P ∨ ¬ P) := by
  intro h
  apply h
  right
  intro hp
  apply h
  left
  exact hp
end Ex03

namespace Ex04
def twice : ℕ → ℕ
  | 0 => 0
  | n + 1 => twice n + 2
example (n : ℕ) : twice n = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [twice, ih]
    ring
def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)
example (n : ℕ) : sumTo n ≤ sumTo (n + 1) := by
  rw [sumTo]
  omega
end Ex04

namespace Ex05
example (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * i + 2)
      = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
example (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega
end Ex05

namespace Ex06
example (n : ℕ) (h : Even n) : Even (n ^ 2) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k ^ 2, by ring⟩
example (m n : ℕ) (hm : Odd m) (hn : Odd n) :
    Even (m + n) := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  exact ⟨a + b + 1, by ring⟩
end Ex06

namespace Ex07
example (key : ∀ a b : ℕ, 0 < b → a ^ 2 ≠ 2 * b ^ 2)
    (a b : ℕ) (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · exact h0
  · exfalso
    exact key a b h0 h
example (key : ∀ a b : ℕ, 0 < b → a ^ 2 ≠ 2 * b ^ 2)
    (a b : ℕ) (hb : 0 < b) : a ^ 2 ≠ 8 * b ^ 2 := by
  intro h
  apply key a (2 * b) (by omega)
  rw [h]
  ring
end Ex07

namespace Ex08
example (p n : ℕ) (hp : p.Prime) (h : p ∣ n) :
    ¬ p ∣ n + 1 := by
  intro h2
  have h3 : p ∣ 1 := (Nat.dvd_add_right h).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
example (n : ℕ) : ∃ p, n < p ∧ p.Prime := by
  obtain ⟨p, hp, hpp⟩ :=
    Nat.exists_infinite_primes (n + 1)
  exact ⟨p, by omega, hpp⟩
end Ex08

namespace Ex09
def halve (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else 1 + halve (n / 2)
termination_by n
decreasing_by
  omega
def myGcd (a b : ℕ) : ℕ :=
  if b = 0 then a else myGcd b (a % b)
termination_by b
decreasing_by
  apply Nat.mod_lt
  omega
example (a : ℕ) : myGcd a 0 = a := by
  rw [myGcd]
  simp
end Ex09

namespace Ex10
example (A B : Set ℕ) : A ∩ B ⊆ A ∪ B := by
  intro x hx
  left
  exact hx.1
example (f : ℕ → ℕ) (A B : Set ℕ) (h : A ⊆ B) :
    f '' A ⊆ f '' B := by
  intro y hy
  obtain ⟨x, hx, hfx⟩ := hy
  exact ⟨x, h hx, hfx⟩
end Ex10

namespace Ex11
example (f : Fin 5 → Fin 4) :
    ∃ x y, x ≠ y ∧ f x = f y :=
  Fintype.exists_ne_map_eq_of_card_lt f (by simp)
example (f : Fin 5 → Fin 4)
    (h : ∃ x y, x ≠ y ∧ f x = f y) :
    ¬ Function.Injective f := by
  intro hf
  obtain ⟨x, y, hxy, hfxy⟩ := h
  exact hxy (hf hfxy)
end Ex11

namespace Ex12
example :
    ¬ ∃ f : ℕ → Set ℕ, Function.Surjective f := by
  intro h
  obtain ⟨f, hf⟩ := h
  exact Function.cantor_surjective f hf
example (f : ℕ → Set ℕ) : ∃ s, ∀ n, f n ≠ s := by
  refine ⟨{x | x ∉ f x}, ?_⟩
  intro n hn
  have h : n ∈ f n ↔ n ∉ f n := by
    constructor
    · intro h1
      rw [hn] at h1
      exact h1
    · intro h2
      rw [hn]
      exact h2
  exact iff_not_self h
end Ex12

namespace Ex13
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have hnp : ¬ P := by
    intro hp
    exact (h.mp hp) hp
  exact hnp (h.mpr hnp)
example {α : Type} (likes : α → α → Prop) :
    ¬ ∃ y, ∀ x, likes y x ↔ ¬ likes x x := by
  intro h
  obtain ⟨y, hy⟩ := h
  have h1 := hy y
  have hn : ¬ likes y y := by
    intro hyy
    exact (h1.mp hyy) hyy
  exact hn (h1.mpr hn)
end Ex13

namespace Ex14
example (n : ℕ) :
    (1 : ℝ) - 1 / 10 ^ n < 1 - 1 / 10 ^ (n + 1) := by
  have h : (1 : ℝ) / 10 ^ (n + 1)
      = 1 / 10 ^ n / 10 := by
    rw [pow_succ]
    field_simp
  have hp : (0 : ℝ) < 1 / 10 ^ n := by positivity
  rw [h]
  linarith
example (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / 2 ^ (i + 1)
      = 1 - 1 / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring
end Ex14

namespace Ex15
example : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |(3 : ℝ) - 3| < ε := by
  intro ε hε
  use 0
  intro _ _
  simp [hε]
example : ∃ N : ℕ, ∀ n ≥ N, (1 : ℝ) / n < 1 / 10 := by
  use 11
  intro n hn
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by linarith)]
  linarith
end Ex15

namespace Ex16
example (a b : ℝ) :
    (a + b) ^ 2 - (a - b) ^ 2 = 4 * a * b := by
  ring
example (x : ℕ) (h : 3 < x) : 10 < 4 * x - 1 := by
  omega
example (x y : ℝ) (h1 : 0 < x) (h2 : x < y) :
    x / 2 < y := by
  linarith
theorem prime_2027 : Nat.Prime 2027 := by
  norm_num
end Ex16

