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

-- 返した手は、規則どおりの手で、全体を x だけ変える
theorem best_move {x : ℕ} {s : List ℕ} :
    ∀ {t}, best x s = some t →
      Nim s t ∧ nimSum t = nimSum s ^^^ x := by
  induction s with
  | nil => simp [best]
  | cons a s ih =>
    intro t h
    unfold best at h
    split_ifs at h with hlt
    · cases h
      refine ⟨.head hlt, ?_⟩
      simp only [nimSum]
      ac_rfl
    · obtain ⟨u, hu, rfl⟩ :=
        Option.map_eq_some_iff.1 h
      refine ⟨.tail (ih hu).1, ?_⟩
      simp only [nimSum, (ih hu).2]
      ac_rfl

theorem play_wins {s t : List ℕ}
    (h : play s = some t) :
    Nim s t ∧ Lose Nim t := by
  obtain ⟨hm, e⟩ := best_move h
  rw [Nat.xor_self] at e
  exact ⟨hm, nim_lose t e⟩

-- 手があるなら、best は見つける
theorem best_finds {x : ℕ} {s t : List ℕ}
    (h : Nim s t) (e : nimSum t = nimSum s ^^^ x) :
    ∃ u, best x s = some u := by
  induction h with
  | @head a b s hab =>
    have : b = a ^^^ x := by
      simp only [nimSum] at e
      rw [Nat.xor_right_comm] at e
      exact Nat.xor_left_inj.1 e
    simp [best, ← this, hab]
  | @tail a s t _ ih =>
    unfold best
    split_ifs
    · exact ⟨_, rfl⟩
    · simp only [nimSum, Nat.xor_assoc] at e
      obtain ⟨u, hu⟩ := ih (Nat.xor_right_inj.1 e)
      exact ⟨a :: u, by simp [hu]⟩

theorem play_finds {s : List ℕ}
    (h : nimSum s ≠ 0) :
    ∃ t, play s = some t := by
  obtain ⟨t, hm, e⟩ :=
    nim_reach s 0 (Nat.pos_of_ne_zero h)
  exact best_finds hm (by rw [e, Nat.xor_self])

-- 相手の番。play に任せれば、最後まで負けない
inductive Safe : List ℕ → Prop
  | mk {s : List ℕ} :
      (∀ t, Nim s t → ∃ u, play t = some u) →
      (∀ t u, Nim s t → play t = some u → Safe u) →
      Safe s

theorem never_lose (k : ℕ) : ∀ s : List ℕ,
    s.sum < k → nimSum s = 0 → Safe s := by
  induction k with
  | zero => intro s h; omega
  | succ k ih =>
    intro s hk h0
    refine .mk (fun t ht => ?_) (fun t u ht hu => ?_)
    · have hne := nim_ne ht
      rw [h0] at hne
      exact play_finds hne
    · obtain ⟨hm, e⟩ := best_move hu
      have h1 := nim_sum_lt ht
      have h2 := nim_sum_lt hm
      exact ih u (by omega) (by rw [e, Nat.xor_self])

theorem play_safe {s t : List ℕ}
    (h : play s = some t) : Safe t := by
  obtain ⟨_, e⟩ := best_move h
  exact never_lose (t.sum + 1) t (by omega)
    (by rw [e, Nat.xor_self])

#print axioms bouton
#print axioms play

-- 勝てない局面では、最初の空でない山から 1 個取る
def nudge : List ℕ → List ℕ
  | [] => []
  | 0 :: s => 0 :: nudge s
  | (a + 1) :: s => a :: s

-- 必勝の手があれば打ち、なければ 1 個取る
def reply (s : List ℕ) : List ℕ :=
  (play s).getD (nudge s)

theorem nudge_move {s : List ℕ} (h : 0 < s.sum) :
    Nim s (nudge s) := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    cases a with
    | zero => exact .tail (ih (by simpa using h))
    | succ a => exact .head (by omega)

-- 石が残っていれば、いつも規則どおりの手を返す
theorem reply_move {s : List ℕ} (h : 0 < s.sum) :
    Nim s (reply s) := by
  unfold reply
  cases e : play s with
  | none => exact nudge_move h
  | some t => exact (play_wins e).1

-- 入力の「2 3」を、二つの数の列にする
def read (line : String) : List ℕ :=
  (line.trimAscii.toString.splitOn " ").filterMap
    (·.toNat?)

-- i 番目の山から k 個取る。打てない手なら none
def take (s : List ℕ) :
    List ℕ → Option (List ℕ)
  | [i + 1, k] =>
    let a := s.getD i 0
    if 0 < k ∧ k ≤ a then some (s.set i (a - k))
    else none
  | _ => none

-- 人が先手の一局
partial def game (s : List ℕ) : IO Unit := do
  IO.println s!"石の山 {s}。何番目から何個？"
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return
  match take s (read line) with
  | none =>
    IO.println "打てない手です。例：2 3"
    game s
  | some t =>
    if t.sum = 0 then
      IO.println "あなたの勝ち"
    else
      let u := reply t
      IO.println s!"あなた {t} → 私 {u}"
      if u.sum = 0 then IO.println "私の勝ち"
      else game u

def main : IO Unit := game [3, 5, 7]

#check @Nat.lt_xor_cases

-- 自分で書く：答え
theorem win_234 : Win Nim [2, 3, 4] := by
  exact nim_win _ (by decide)

end Ch09
