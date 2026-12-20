import Mathlib

namespace Ch11

-- 表で計算する
def mex (l : List ℕ) : ℕ :=
  ((List.range (l.length + 1)).find?
    (!l.contains ·)).getD 0

def grundy (ks : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let t := grundy ks n
    t ++ [mex ((ks.filter (· ≤ n)).map
      fun k => t.getD (n - k) 0)]

#eval grundy [1, 2, 3] 13
#eval grundy [1, 3, 4] 15

inductive Win {P : Type*} (move : P → P → Prop) :
    P → Prop
  | mk {p q : P} : move p q →
      (∀ r, move q r → Win move r) → Win move p

def Lose {P : Type*} (move : P → P → Prop)
    (p : P) : Prop :=
  ∀ q, move p q → Win move q

-- 二つのゲームを並べて、どちらか一方で動く
inductive Side {P Q : Type*} (m : P → P → Prop)
    (n : Q → Q → Prop) : P × Q → P × Q → Prop
  | left {p p' q} : m p p' → Side m n (p, q) (p', q)
  | right {p q q'} : n q q' → Side m n (p, q) (p, q')

-- 石取り（1〜3 個）を二山
def Take (n m : ℕ) : Prop := m < n ∧ n ≤ m + 3

-- グランディ数の二つの性質
structure IsGrundy {P : Type*}
    (move : P → P → Prop) (g : P → ℕ) : Prop where
  ne : ∀ p q, move p q → g q ≠ g p
  reach : ∀ p, ∀ v < g p, ∃ q, move p q ∧ g q = v

theorem take_grundy :
    IsGrundy Take (fun n => n % 4) where
  ne := by
    intro p q h
    unfold Take at h
    omega
  reach := by
    intro p v hv
    refine ⟨p - (p % 4 - v), ?_, by omega⟩
    unfold Take
    omega

-- 一つの数の山（ニム）のグランディ数は、石の数
def Pile (n m : ℕ) : Prop := m < n

theorem pile_grundy : IsGrundy Pile (fun n => n) where
  ne := fun _ _ h => Nat.ne_of_lt h
  reach := fun _ v hv => ⟨v, hv, rfl⟩

theorem side_grundy {P Q : Type*}
    {m : P → P → Prop} {n : Q → Q → Prop}
    {g : P → ℕ} {h : Q → ℕ}
    (hg : IsGrundy m g) (hh : IsGrundy n h) :
    IsGrundy (Side m n)
      (fun x => g x.1 ^^^ h x.2) where
  ne := by
    rintro _ _ (⟨hm⟩ | ⟨hn⟩) e
    · exact hg.ne _ _ hm (Nat.xor_left_inj.1 e)
    · exact hh.ne _ _ hn (Nat.xor_right_inj.1 e)
  reach := by
    rintro ⟨p, q⟩ v hv
    rcases Nat.lt_xor_cases hv with h1 | h1
    · obtain ⟨p', hm, e⟩ := hg.reach p _ h1
      refine ⟨(p', q), .left hm, ?_⟩
      dsimp only
      rw [e, Nat.xor_assoc, Nat.xor_self,
        Nat.xor_zero]
    · obtain ⟨q', hn, e⟩ := hh.reach q _ h1
      refine ⟨(p, q'), .right hn, ?_⟩
      dsimp only
      rw [e, Nat.xor_comm v (g p),
        ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

-- 0 かどうかで、勝ち負けが決まる
theorem grundy_win {P : Type*}
    {move : P → P → Prop} {g : P → ℕ}
    (wf : WellFounded (fun q p => move p q))
    (hg : IsGrundy move g) (p : P) :
    (g p ≠ 0 → Win move p) ∧
    (g p = 0 → Lose move p) := by
  induction p using wf.induction with
  | _ p ih =>
    constructor
    · intro h0
      obtain ⟨q, hm, e⟩ :=
        hg.reach p 0 (Nat.pos_of_ne_zero h0)
      exact .mk hm ((ih q hm).2 e)
    · intro h0 q hm
      apply (ih q hm).1
      rw [← h0]
      exact hg.ne p q hm

-- 二つとも終わるなら、並べても終わる
theorem side_ends {P Q : Type*}
    {m : P → P → Prop} {n : Q → Q → Prop}
    (hm : WellFounded (fun q p => m p q))
    (hn : WellFounded (fun q p => n p q)) :
    WellFounded (fun y x => Side m n x y) := by
  constructor
  rintro ⟨p, q⟩
  induction p using hm.induction generalizing q with
  | _ p ihp =>
    induction q using hn.induction with
    | _ q ihq =>
      constructor
      rintro _ (⟨h⟩ | ⟨h⟩)
      · exact ihp _ h q
      · exact ihq _ h

theorem pile_ends :
    WellFounded (fun m n => Pile n m) :=
  wellFounded_lt

theorem take_ends :
    WellFounded (fun m n => Take n m) :=
  Subrelation.wf (fun h => h.1) pile_ends

-- 左に 6 個、右に 3 個。先手の勝ち
theorem saeki : Win (Side Take Pile) (6, 3) :=
  (grundy_win (side_ends take_ends pile_ends)
    (side_grundy take_grundy pile_grundy)
    (6, 3)).1 (by decide)

-- どんなゲームにも、グランディ数がある
theorem exists_grundy {P : Type*}
    {move : P → P → Prop}
    (wf : WellFounded (fun q p => move p q))
    (fin : ∀ p, {q | move p q}.Finite) :
    ∃ g, IsGrundy move g := by
  classical
  -- 行き先の数に出てこない、いちばん小さい数
  let F : (p : P) → ((q : P) → move p q → ℕ) → ℕ :=
    fun p g => sInf {v | ∀ q h, g q h ≠ v}
  let g : P → ℕ := wf.fix F
  have hg : ∀ p, g p =
      sInf {v | ∀ q, move p q → g q ≠ v} :=
    fun p => wf.fix_eq F p
  refine ⟨g, ?_, ?_⟩
  · intro p q hm e
    have hne : {v | ∀ q, move p q →
        g q ≠ v}.Nonempty := by
      obtain ⟨v, hv⟩ :=
        ((fin p).image g).infinite_compl.nonempty
      exact ⟨v, fun q hq e => hv ⟨q, hq, e⟩⟩
    have := Nat.sInf_mem hne
    rw [← hg p] at this
    exact this q hm e
  · intro p v hv
    rw [hg p] at hv
    have := Nat.notMem_of_lt_sInf hv
    by_contra! h
    exact this h

-- どんなゲームも、ニムの一山と同じ
theorem same_as_pile {P : Type*}
    {move : P → P → Prop} {g : P → ℕ}
    (wf : WellFounded (fun q p => move p q))
    (hg : IsGrundy move g) (p : P) :
    Lose (Side move Pile) (p, g p) :=
  (grundy_win (side_ends wf pile_ends)
    (side_grundy hg pile_grundy)
    (p, g p)).2 (Nat.xor_self _)

-- 自分で書く：答え
theorem saeki_seven :
    Lose (Side Take Pile) (7, 3) :=
  (grundy_win (side_ends take_ends pile_ends)
    (side_grundy take_grundy pile_grundy)
    (7, 3)).2 (by decide)

end Ch11
