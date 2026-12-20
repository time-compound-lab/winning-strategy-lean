import Mathlib

namespace Ch00

def win : ℕ → Bool
  | 0 => false
  | 1 => !win 0
  | 2 => !win 1 || !win 0
  | n + 3 => !win (n + 2) || !win (n + 1) || !win n

#eval (List.range 13).map win

example : ∀ x : ℤ, ∃ y : ℤ, x < y := by
  intro x
  use x + 1
  omega

example (h : ∃ n : ℕ, 10 < n) : ∃ m : ℕ, 9 < m := by
  obtain ⟨n, hn⟩ := h
  use n
  omega

example : ∀ a b : Fin 8, a + b = b + a := by
  decide

end Ch00
