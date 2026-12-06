import Mathlib

/-! 第9章　ユークリッドの互除法は正しく、必ず止まる -/

namespace Ch09

-- 9.2 互除法を関数として書く
def myGcd (a b : ℕ) : ℕ :=
  if b = 0 then a else myGcd b (a % b)
termination_by b
decreasing_by
  apply Nat.mod_lt
  omega

#eval myGcd 1071 1029

-- 9.4 結果は a と b の公約数
theorem myGcd_dvd (b : ℕ) :
    ∀ a, myGcd a b ∣ a ∧ myGcd a b ∣ b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a
    rw [myGcd]
    split_ifs with hb
    · subst hb
      simp
    · have hlt : a % b < b :=
        Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      obtain ⟨h1, h2⟩ := ih (a % b) hlt b
      exact ⟨(Nat.dvd_mod_iff h1).mp h2, h1⟩

-- 9.5 どの公約数も結果を割り切る
theorem dvd_myGcd (b : ℕ) :
    ∀ a d, d ∣ a → d ∣ b → d ∣ myGcd a b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a d hda hdb
    rw [myGcd]
    split_ifs with hb
    · exact hda
    · have hlt : a % b < b :=
        Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      exact ih (a % b) hlt b d hdb
        ((Nat.dvd_mod_iff hdb).mpr hda)

-- 9.6 Mathlib の gcd と一致する
theorem myGcd_eq_gcd (a b : ℕ) :
    myGcd a b = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (myGcd_dvd b a).1
      (myGcd_dvd b a).2
  · exact dvd_myGcd b a _
      (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

end Ch09
