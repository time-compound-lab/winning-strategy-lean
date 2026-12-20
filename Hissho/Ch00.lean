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

-- 空の画面に貼れるように、win をもう一度書く
namespace Ch00b

def win : ℕ → Bool
  | 0 => false
  | 1 => !win 0
  | 2 => !win 1 || !win 0
  | n + 3 => !win (n + 2) || !win (n + 1) || !win n

-- n 個を渡した人の負けなら、あと 1〜3 個多いと勝ち
theorem give (n : ℕ) (h : win n = false) :
    win (n + 1) = true ∧ win (n + 2) = true ∧
      win (n + 3) = true := by
  rcases n with _ | _ | _ | n <;> simp_all [win]

theorem four (k : ℕ) : win (4 * k) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := give (4 * k) ih
    change (!win (4 * k + 3) || !win (4 * k + 2) ||
      !win (4 * k + 1)) = false
    rw [h1, h2, h3]
    rfl

end Ch00b
