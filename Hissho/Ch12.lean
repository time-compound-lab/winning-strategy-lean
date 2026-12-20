import Mathlib

namespace Games

-- 左の人の行き先と、右の人の行き先
inductive G : Type 1
  | mk (α β : Type) (l : α → G) (r : β → G) : G

def zero : G := ⟨Empty, Empty, nofun, nofun⟩
def one : G :=
  ⟨Unit, Empty, fun _ => zero, nofun⟩
def starG : G :=
  ⟨Unit, Unit, fun _ => zero, fun _ => zero⟩
def half : G :=
  ⟨Unit, Unit, fun _ => zero, fun _ => one⟩

-- le と lf を同時に決める
def row {α β : Type} (xl : α → G → Prop × Prop)
    (xr : β → G → Prop × Prop) : G → Prop × Prop
  | ⟨γ, δ, l, r⟩ =>
    ((∀ i, (xl i ⟨γ, δ, l, r⟩).2) ∧
        ∀ j, (row xl xr (r j)).2,
      (∃ i, (row xl xr (l i)).1) ∨
        ∃ j, (xr j ⟨γ, δ, l, r⟩).1)

def both : G → G → Prop × Prop
  | ⟨_, _, l, r⟩ =>
    row (fun i => both (l i)) (fun j => both (r j))

def le (x y : G) : Prop := (both x y).1
def lf (x y : G) : Prop := (both x y).2

-- 左の手・右の手と、その行き先
def G.L : G → Type
  | ⟨α, _, _, _⟩ => α
def G.R : G → Type
  | ⟨_, β, _, _⟩ => β
def G.goL : (x : G) → x.L → G
  | ⟨_, _, l, _⟩ => l
def G.goR : (x : G) → x.R → G
  | ⟨_, _, _, r⟩ => r

theorem le_iff {x y : G} : le x y ↔
    (∀ i, lf (x.goL i) y) ∧
    (∀ j, lf x (y.goR j)) := by
  cases x; cases y; rfl

theorem lf_iff {x y : G} : lf x y ↔
    (∃ i, le x (y.goL i)) ∨
    (∃ j, le (x.goR j) y) := by
  cases x; cases y; rfl

-- 一つのゲームで、左の人は（後手で・先手で）勝てるか
def wins : G → Prop × Prop
  | ⟨_, _, l, r⟩ =>
    (∀ j, (wins (r j)).2, ∃ i, (wins (l i)).1)

theorem wins_iff (x : G) :
    (le zero x ↔ (wins x).1) ∧
    (lf zero x ↔ (wins x).2) := by
  induction x with
  | mk α β l r ihl ihr =>
    constructor
    · rw [le_iff]
      constructor
      · intro h j
        exact (ihr j).2.1 (h.2 j)
      · intro h
        exact ⟨nofun, fun j => (ihr j).2.2 (h j)⟩
    · rw [lf_iff]
      constructor
      · rintro (⟨i, h⟩ | ⟨j, -⟩)
        · exact ⟨i, (ihl i).1.1 h⟩
        · exact j.elim
      · rintro ⟨i, h⟩
        exact .inl ⟨i, (ihl i).1.2 h⟩

example : le zero one ∧ ¬ le one zero := by
  simp [le, both, row, zero, one]

example : ¬ le zero starG ∧ ¬ le starG zero := by
  simp [le, both, row, zero, starG]

example : le zero half ∧ ¬ le half zero ∧
    le half one ∧ ¬ le one half := by
  simp [le, both, row, zero, half, one]

theorem le_self (x : G) : le x x := by
  induction x with
  | mk α β l r ihl ihr =>
    rw [le_iff]
    constructor
    · intro i
      exact lf_iff.2 (.inl ⟨i, ihl i⟩)
    · intro j
      exact lf_iff.2 (.inr ⟨j, ihr j⟩)

-- lf x y は「y ≤ x ではない」
theorem le_or_lf (x : G) : ∀ y,
    (¬ le x y ↔ lf y x) ∧
    (¬ le y x ↔ lf x y) := by
  induction x with
  | mk α β a b iha ihb =>
    intro y
    induction y with
    | mk γ δ c d ihc ihd =>
      constructor
      · rw [le_iff, lf_iff, not_and_or, not_forall,
          not_forall]
        exact or_congr
          (exists_congr fun i =>
            not_iff_comm.1 (iha i _).2)
          (exists_congr fun j =>
            not_iff_comm.1 (ihd j).2)
      · rw [le_iff, lf_iff, not_and_or, not_forall,
          not_forall]
        exact or_congr
          (exists_congr fun i =>
            not_iff_comm.1 (ihc i).1)
          (exists_congr fun j =>
            not_iff_comm.1 (ihb j _).1)

theorem nle_iff {x y : G} : ¬ le x y ↔ lf y x :=
  (le_or_lf x y).1

theorem nlf_iff {x y : G} : ¬ lf x y ↔ le y x :=
  not_iff_comm.1 nle_iff

-- 推移律。三つの向きをまとめて示す
def T (x y z : G) : Prop :=
  le x y → le y z → le x z

theorem trans_step {x y z : G}
    (h1 : ∀ i, T y z (x.goL i))
    (h2 : ∀ j, T (z.goR j) x y) : T x y z := by
  intro hxy hyz
  rw [le_iff]
  constructor
  · intro i
    by_contra h
    have := h1 i hyz (nlf_iff.1 h)
    exact nle_iff.2 ((le_iff.1 hxy).1 i) this
  · intro j
    by_contra h
    have := h2 j (nlf_iff.1 h) hxy
    exact nle_iff.2 ((le_iff.1 hyz).2 j) this

theorem trans_all (x : G) : ∀ y z,
    T x y z ∧ T y z x ∧ T z x y := by
  induction x with
  | mk α β a b iha ihb =>
    intro y
    induction y with
    | mk γ δ c d ihc ihd =>
      intro z
      induction z with
      | mk ζ η e f ihe ihf =>
        refine ⟨trans_step ?_ ?_,
          trans_step ?_ ?_, trans_step ?_ ?_⟩
        · exact fun i => (iha i _ _).2.1
        · exact fun j => (ihf j).2.2
        · exact fun i => (ihc i _).2.2
        · exact fun j => (ihb j _ _).1
        · exact fun i => (ihe i).1
        · exact fun j => (ihd j _).2.1

theorem le_chain {x y z : G} (h1 : le x y)
    (h2 : le y z) : le x z :=
  (trans_all x y z).1 h1 h2

-- 同じとみなす
def eqv (x y : G) : Prop := le x y ∧ le y x

-- 足し算と符号
def addRow {α β : Type} (xl : α → G → G)
    (xr : β → G → G) : G → G
  | ⟨γ, δ, l, r⟩ =>
    ⟨α ⊕ γ, β ⊕ δ,
      Sum.elim (fun i => xl i ⟨γ, δ, l, r⟩)
        (fun i => addRow xl xr (l i)),
      Sum.elim (fun j => xr j ⟨γ, δ, l, r⟩)
        (fun j => addRow xl xr (r j))⟩

def add : G → G → G
  | ⟨_, _, l, r⟩ =>
    addRow (fun i => add (l i)) (fun j => add (r j))

def neg : G → G
  | ⟨α, β, l, r⟩ =>
    ⟨β, α, fun j => neg (r j), fun i => neg (l i)⟩

-- 和の手は、どちらか一方での手
theorem plus_le {x y w : G} : le (add x y) w ↔
    (∀ i, lf (add (x.goL i) y) w) ∧
    (∀ i, lf (add x (y.goL i)) w) ∧
    (∀ j, lf (add x y) (w.goR j)) := by
  cases x; cases y
  rw [le_iff, ← and_assoc]
  exact and_congr_left' Sum.forall

theorem le_plus {x y w : G} : le w (add x y) ↔
    (∀ i, lf (w.goL i) (add x y)) ∧
    (∀ j, lf w (add (x.goR j) y)) ∧
    (∀ j, lf w (add x (y.goR j))) := by
  cases x; cases y
  rw [le_iff]
  exact and_congr_right' Sum.forall

theorem plus_lf {x y w : G} : lf (add x y) w ↔
    (∃ i, le (add x y) (w.goL i)) ∨
    (∃ j, le (add (x.goR j) y) w) ∨
    (∃ j, le (add x (y.goR j)) w) := by
  cases x; cases y
  rw [lf_iff]
  exact or_congr_right Sum.exists

theorem lf_plus {x y w : G} : lf w (add x y) ↔
    (∃ i, le w (add (x.goL i) y)) ∨
    (∃ i, le w (add x (y.goL i))) ∨
    (∃ j, le (w.goR j) (add x y)) := by
  cases x; cases y
  rw [lf_iff, ← or_assoc]
  exact or_congr_left Sum.exists

-- 真似をすれば、後手は負けない
theorem mimic (x : G) : eqv (add x (neg x)) zero := by
  induction x with
  | mk α β l r ihl ihr =>
    constructor
    · rw [plus_le]
      refine ⟨fun i => ?_, fun j => ?_, nofun⟩
      · exact plus_lf.2 (.inr (.inr ⟨i, (ihl i).1⟩))
      · exact plus_lf.2 (.inr (.inl ⟨j, (ihr j).1⟩))
    · rw [le_plus]
      refine ⟨nofun, fun j => ?_, fun i => ?_⟩
      · exact lf_plus.2 (.inr (.inl ⟨j, (ihr j).2⟩))
      · exact lf_plus.2 (.inl ⟨i, (ihl i).2⟩)

theorem half_add_half :
    eqv (add half half) one := by
  constructor <;>
    simp [le, both, row, zero, half, one, add, addRow]

theorem star_twice :
    eqv (add starG starG) zero := by
  constructor <;>
    simp [le, both, row, zero, starG, add, addRow]

#print axioms le_chain

end Games
