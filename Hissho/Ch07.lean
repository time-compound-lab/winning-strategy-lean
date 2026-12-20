import Mathlib

namespace Ch07

-- 手番の人が必ず勝てる局面
inductive Win {P : Type*} (move : P → P → Prop) :
    P → Prop
  | mk {p q : P} : move p q →
      (∀ r, move q r → Win move r) → Win move p

-- どう動いても、相手が必ず勝てる局面
def Lose {P : Type*} (move : P → P → Prop)
    (p : P) : Prop :=
  ∀ q, move p q → Win move q

theorem win_iff {P : Type*} {move : P → P → Prop}
    {p : P} :
    Win move p ↔ ∃ q, move p q ∧ Lose move q := by
  constructor
  · rintro ⟨m, h⟩
    exact ⟨_, m, h⟩
  · rintro ⟨q, m, h⟩
    exact .mk m h

-- 石取り：1〜3 個取る
def Take (n m : ℕ) : Prop := m < n ∧ n ≤ m + 3

theorem lose_four (k : ℕ) :
    Lose Take (4 * k) := by
  induction k with
  | zero =>
    intro q hq
    unfold Take at hq
    omega
  | succ k ih =>
    intro q hq
    unfold Take at hq
    refine .mk (q := 4 * k) ?_ ih
    unfold Take
    omega

theorem win_other (n : ℕ) (h : n % 4 ≠ 0) :
    Win Take n := by
  refine .mk (q := 4 * (n / 4)) ?_
    (lose_four (n / 4))
  unfold Take
  omega

theorem not_both {P : Type*}
    {move : P → P → Prop} {p : P}
    (h : Win move p) : ¬ Lose move p := by
  induction h with
  | @mk p q m h ih =>
    intro hl
    obtain ⟨r, hr, hr2⟩ := win_iff.1 (hl q m)
    exact ih r hr hr2

theorem stones (n : ℕ) :
    Win Take n ↔ n % 4 ≠ 0 := by
  constructor
  · intro h h0
    have := lose_four (n / 4)
    rw [show 4 * (n / 4) = n by omega] at this
    exact not_both h this
  · exact win_other n

-- 取ってよい数を変える：1、3、4 個
def table (ks : List ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let t := table ks n
    t ++ [ks.any fun k =>
      k ≤ n && !t.getD (n - k) true]

#eval table [1, 2, 3] 13
#eval ((List.range 22).filter
  fun n => !(table [1, 3, 4] 22).getD n true)

-- はじめにの win（同じもの）
def win : ℕ → Bool
  | 0 => false
  | 1 => !win 0
  | 2 => !win 1 || !win 0
  | n + 3 => !win (n + 2) || !win (n + 1) || !win n

theorem win_mod (n : ℕ) :
    win n = true ↔ n % 4 ≠ 0 := by
  induction n using win.induct with
  | case1 => simp [win]
  | case2 => simp [win]
  | case3 => simp [win]
  | case4 n h1 h2 h3 =>
    rw [win]
    simp only [Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, h1, h2, h3]
    omega

-- win の true は、本当に「必ず勝てる」
theorem win_right (n : ℕ) :
    win n = true ↔ Win Take n :=
  (win_mod n).trans (stones n).symm

-- 自分で書く：答え
theorem win_21 : Win Take 21 := by
  exact win_other 21 (by decide)

end Ch07
