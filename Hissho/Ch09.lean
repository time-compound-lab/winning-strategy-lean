import Mathlib

namespace Ch09

inductive Win {P : Type*} (move : P → P → Prop) :
    P → Prop
  | mk {p q : P} : move p q →
      (∀ r, move q r → Win move r) → Win move p

def Lose {P : Type*} (move : P → P → Prop)
    (p : P) : Prop :=
  ∀ q, move p q → Win move q

-- 山の一つを、小さくする
inductive Nim : List ℕ → List ℕ → Prop
  | head {a b s} : b < a → Nim (a :: s) (b :: s)
  | tail {a s t} : Nim s t → Nim (a :: s) (a :: t)

def nimSum : List ℕ → ℕ
  | [] => 0
  | a :: s => a ^^^ nimSum s

#eval nimSum [3, 5, 7]
#eval nimSum [1, 2, 3]

theorem nim_ne {s t : List ℕ} (h : Nim s t) :
    nimSum t ≠ nimSum s := by
  induction h with
  | head hab =>
    intro e
    simp only [nimSum] at e
    have := Nat.xor_left_inj.1 e
    omega
  | tail _ ih =>
    intro e
    simp only [nimSum] at e
    exact ih (Nat.xor_right_inj.1 e)

theorem nim_reach (s : List ℕ) :
    ∀ v < nimSum s, ∃ t, Nim s t ∧ nimSum t = v := by
  induction s with
  | nil =>
    intro v hv
    simp [nimSum] at hv
  | cons a s ih =>
    intro v hv
    rcases Nat.lt_xor_cases hv with h | h
    · refine ⟨(v ^^^ nimSum s) :: s, .head h, ?_⟩
      rw [nimSum, Nat.xor_assoc, Nat.xor_self,
        Nat.xor_zero]
    · obtain ⟨t, ht, e⟩ := ih _ h
      refine ⟨a :: t, .tail ht, ?_⟩
      rw [nimSum, e, Nat.xor_comm v a,
        ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem nim_sum_lt {s t : List ℕ} (h : Nim s t) :
    t.sum < s.sum := by
  induction h with
  | head hab => simpa using hab
  | tail _ ih => simpa using ih

theorem bouton (n : ℕ) : ∀ s : List ℕ, s.sum < n →
    (nimSum s ≠ 0 → Win Nim s) ∧
    (nimSum s = 0 → Lose Nim s) := by
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s hs
    constructor
    · intro h0
      obtain ⟨t, ht, e⟩ :=
        nim_reach s 0 (Nat.pos_of_ne_zero h0)
      have := nim_sum_lt ht
      exact .mk ht ((ih t (by omega)).2 e)
    · intro h0 t ht
      have := nim_sum_lt ht
      apply (ih t (by omega)).1
      rw [← h0]
      exact nim_ne ht

theorem nim_win (s : List ℕ) (h : nimSum s ≠ 0) :
    Win Nim s :=
  (bouton (s.sum + 1) s (by omega)).1 h

theorem nim_lose (s : List ℕ) (h : nimSum s = 0) :
    Lose Nim s :=
  (bouton (s.sum + 1) s (by omega)).2 h

-- 必勝法をプログラムにする
def best : ℕ → List ℕ → Option (List ℕ)
  | _, [] => none
  | x, a :: s =>
    if a ^^^ x < a then some ((a ^^^ x) :: s)
    else (best x s).map (a :: ·)

def play (s : List ℕ) : Option (List ℕ) :=
  best (nimSum s) s

#eval play [3, 5, 7]
#eval play [7, 11, 13]
#eval play [1, 2, 3]

#check @Nat.lt_xor_cases

end Ch09
