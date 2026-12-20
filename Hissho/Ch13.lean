import Hissho.Ch12

namespace Games

-- 足し算は、同じとみなしても壊れない
theorem add_mono (x : G) : ∀ y z,
    (le x y → le (add x z) (add y z)) ∧
    (lf x y → lf (add x z) (add y z)) := by
  induction x with
  | mk α β a b iha ihb =>
    intro y
    induction y with
    | mk γ δ c d ihc ihd =>
      intro z
      induction z with
      | mk ζ η e f ihe ihf =>
        constructor
        · intro h
          rw [plus_le]
          refine ⟨fun i => ?_, fun i => ?_, ?_⟩
          · exact (iha i _ _).2 ((le_iff.1 h).1 i)
          · exact lf_plus.2 (.inr (.inl
              ⟨i, (ihe i).1 h⟩))
          · rintro (j | j)
            · exact (ihd j _).2 ((le_iff.1 h).2 j)
            · exact plus_lf.2 (.inr (.inr
                ⟨j, (ihf j).1 h⟩))
        · intro h
          rcases lf_iff.1 h with ⟨i, p⟩ | ⟨j, p⟩
          · exact lf_plus.2 (.inl ⟨i, (ihc i _).1 p⟩)
          · exact plus_lf.2 (.inr (.inl
              ⟨j, (ihb j _ _).1 p⟩))

theorem add_comm_le (x : G) : ∀ y,
    le (add x y) (add y x) := by
  induction x with
  | mk α β a b iha ihb =>
    intro y
    induction y with
    | mk γ δ c d ihc ihd =>
      rw [plus_le]
      refine ⟨fun i => ?_, fun i => ?_, ?_⟩
      · exact lf_plus.2 (.inr (.inl ⟨i, iha i _⟩))
      · exact lf_plus.2 (.inl ⟨i, ihc i⟩)
      · rintro (j | j)
        · exact plus_lf.2 (.inr (.inr ⟨j, ihd j⟩))
        · exact plus_lf.2 (.inr (.inl ⟨j, ihb j _⟩))

theorem add_le_both {x x' y y' : G} (h : le x x')
    (k : le y y') : le (add x y) (add x' y') :=
  le_chain ((add_mono x x' y).1 h)
    (le_chain (add_comm_le x' y)
      (le_chain ((add_mono y y' x').1 k)
        (add_comm_le y' x')))

-- 三つを足すとき、どこから足しても同じ
theorem add_assoc_le (x : G) : ∀ y z,
    le (add (add x y) z) (add x (add y z)) := by
  induction x with
  | mk α β a b iha ihb =>
    intro y
    induction y with
    | mk γ δ c d ihc ihd =>
      intro z
      induction z with
      | mk ζ η e f ihe ihf =>
        rw [plus_le]
        refine ⟨?_, fun i => ?_, ?_⟩
        · rintro (i | i)
          · exact lf_plus.2 (.inl ⟨i, iha i _ _⟩)
          · exact lf_plus.2 (.inr (.inl
              ⟨.inl i, ihc i _⟩))
        · exact lf_plus.2 (.inr (.inl
            ⟨.inr i, ihe i⟩))
        · rintro (j | j | j)
          · exact plus_lf.2 (.inr (.inl
              ⟨.inl j, ihb j _ _⟩))
          · exact plus_lf.2 (.inr (.inl
              ⟨.inr j, ihd j _⟩))
          · exact plus_lf.2 (.inr (.inr
              ⟨j, ihf j⟩))

theorem add_assoc_eqv (x y z : G) :
    eqv (add (add x y) z) (add x (add y z)) :=
  ⟨add_assoc_le x y z,
    le_chain (add_comm_le x (add y z))
      (le_chain (add_assoc_le y z x)
        (le_chain (add_comm_le y (add z x))
          (le_chain (add_assoc_le z x y)
            (add_comm_le z (add x y)))))⟩

-- 0 を足しても変わらない
theorem zero_plus (x : G) : eqv (add zero x) x := by
  induction x with
  | mk α β a b iha ihb =>
    constructor
    · rw [plus_le]
      exact ⟨nofun,
        fun i => lf_iff.2 (.inl ⟨i, (iha i).1⟩),
        fun j => plus_lf.2 (.inr (.inr
          ⟨j, (ihb j).1⟩))⟩
    · rw [le_plus]
      exact ⟨fun i => lf_plus.2 (.inr (.inl
          ⟨i, (iha i).2⟩)), nofun,
        fun j => lf_iff.2 (.inr ⟨j, (ihb j).2⟩)⟩

-- 差を打って比べる：x ≤ y は、y と −x を並べて、
-- 左の人が後手でも勝てること
theorem le_iff_play {x y : G} :
    le x y ↔ le zero (add y (neg x)) := by
  constructor
  · intro h
    exact le_chain (mimic x).2
      ((add_mono x y (neg x)).1 h)
  · intro h
    have back : le (add (neg x) x) zero :=
      le_chain (add_comm_le _ _) (mimic x).1
    exact le_chain (zero_plus x).2
      (le_chain ((add_mono _ _ x).1 h)
        (le_chain (add_assoc_le y (neg x) x)
          (le_chain (add_le_both (le_self y) back)
            (le_chain (add_comm_le y zero)
              (zero_plus y).1))))

-- 席を替えると、大小が逆になる
theorem neg_flip (x : G) : ∀ y,
    (le x y → le (neg y) (neg x)) ∧
    (lf x y → lf (neg y) (neg x)) := by
  induction x with
  | mk α β a b iha ihb =>
    intro y
    induction y with
    | mk γ δ c d ihc ihd =>
      constructor
      · intro h
        rw [le_iff]
        exact
          ⟨fun j => (ihd j).2 ((le_iff.1 h).2 j),
          fun i => (iha i _).2 ((le_iff.1 h).1 i)⟩
      · intro h
        rcases lf_iff.1 h with ⟨i, p⟩ | ⟨j, p⟩
        · exact lf_iff.2 (.inr ⟨i, (ihc i).1 p⟩)
        · exact lf_iff.2 (.inl ⟨j, (ihb j _).1 p⟩)

-- 数：左の手が、右の手より本当に小さい
def IsNum : G → Prop
  | ⟨_, _, l, r⟩ =>
    (∀ i j, lf (l i) (r j)) ∧
    (∀ i, IsNum (l i)) ∧ (∀ j, IsNum (r j))

theorem num_iff {x : G} : IsNum x ↔
    (∀ i j, lf (x.goL i) (x.goR j)) ∧
    (∀ i, IsNum (x.goL i)) ∧
    (∀ j, IsNum (x.goR j)) := by
  cases x; rfl

theorem num_zero : IsNum zero :=
  ⟨nofun, nofun, nofun⟩

theorem num_one : IsNum one :=
  ⟨fun _ => nofun, fun _ => num_zero, nofun⟩

theorem num_half : IsNum half := by
  refine ⟨fun _ _ => ?_, fun _ => num_zero,
    fun _ => num_one⟩
  simp [lf, both, row, zero, one]

theorem star_not_num : ¬ IsNum starG := by
  intro h
  exact nle_iff.2 (h.1 () ()) (le_self zero)

-- 数のゲームは、先手の勝ちにならない
theorem no_first_win {x : G} (hx : IsNum x) :
    ¬ (lf zero x ∧ lf x zero) := by
  rintro ⟨h1, h2⟩
  rcases lf_iff.1 h1 with ⟨i, p⟩ | ⟨j, -⟩
  · rcases lf_iff.1 h2 with ⟨j, -⟩ | ⟨j, q⟩
    · exact j.elim
    · exact nle_iff.2 ((num_iff.1 hx).1 i j)
        (le_chain q p)
  · exact j.elim

-- 席を替えても、数は数
theorem num_neg (x : G) :
    IsNum x → IsNum (neg x) := by
  induction x with
  | mk α β a b iha ihb =>
    intro hx
    exact ⟨fun j i => (neg_flip _ _).2 (hx.1 i j),
      fun j => ihb j (hx.2.2 j),
      fun i => iha i (hx.2.1 i)⟩

theorem lf_goL (x : G) (i : x.L) : lf (x.goL i) x :=
  (le_iff.1 (le_self x)).1 i

theorem lf_goR (x : G) (j : x.R) : lf x (x.goR j) :=
  (le_iff.1 (le_self x)).2 j

theorem lf_of_le_lf {x y z : G} (h1 : le x y)
    (h2 : lf y z) : lf x z := by
  rw [← nle_iff] at h2 ⊢
  exact fun h => h2 (le_chain h h1)

theorem lf_of_lf_le {x y z : G} (h1 : lf x y)
    (h2 : le y z) : lf x z := by
  rw [← nle_iff] at h1 ⊢
  exact fun h => h1 (le_chain h2 h)

-- 数どうしでは、両方が「より小さい」ことはない
theorem lf_asymm (x : G) : ∀ y, IsNum x → IsNum y →
    lf x y → ¬ lf y x := by
  induction x with
  | mk α β a b iha ihb =>
    intro y
    induction y with
    | mk γ δ c d ihc ihd =>
      intro hx hy h1 h2
      rcases lf_iff.1 h1 with ⟨i, p⟩ | ⟨j, p⟩ <;>
      rcases lf_iff.1 h2 with ⟨k, q⟩ | ⟨k, q⟩
      · exact iha k _ (hx.2.1 k) (hy.2.1 i)
          ((le_iff.1 p).1 k) ((le_iff.1 q).1 i)
      · exact nle_iff.2 (hy.1 i k) (le_chain q p)
      · exact nle_iff.2 (hx.1 k j) (le_chain p q)
      · exact ihb j _ (hx.2.2 j) (hy.2.2 k)
          ((le_iff.1 p).2 k) ((le_iff.1 q).2 j)

theorem num_total {x y : G} (hx : IsNum x)
    (hy : IsNum y) : le x y ∨ le y x := by
  by_contra! h
  exact lf_asymm x y hx hy
    (nle_iff.1 h.2) (nle_iff.1 h.1)

theorem le_of_lf {x y : G} (hx : IsNum x)
    (hy : IsNum y) (h : lf x y) : le x y :=
  nlf_iff.1 (lf_asymm x y hx hy h)

-- 和が数であることを、手の形で言い直す
theorem num_add_iff {x y : G} : IsNum (add x y) ↔
    ((∀ i j, lf (add (x.goL i) y)
        (add (x.goR j) y)) ∧
     (∀ i j, lf (add (x.goL i) y)
        (add x (y.goR j))) ∧
     (∀ i j, lf (add x (y.goL i))
        (add (x.goR j) y)) ∧
     (∀ i j, lf (add x (y.goL i))
        (add x (y.goR j)))) ∧
    ((∀ i, IsNum (add (x.goL i) y)) ∧
     (∀ i, IsNum (add x (y.goL i)))) ∧
    ((∀ j, IsNum (add (x.goR j) y)) ∧
     (∀ j, IsNum (add x (y.goR j)))) := by
  cases x; cases y
  rw [num_iff]
  refine and_congr ?_
    (and_congr Sum.forall Sum.forall)
  constructor
  · intro h
    exact ⟨fun i j => h (.inl i) (.inl j),
      fun i j => h (.inl i) (.inr j),
      fun i j => h (.inr i) (.inl j),
      fun i j => h (.inr i) (.inr j)⟩
  · rintro ⟨h1, h2, h3, h4⟩ (i | i) (j | j)
    · exact h1 i j
    · exact h2 i j
    · exact h3 i j
    · exact h4 i j

theorem goL_le {x : G} (hx : IsNum x) (i : x.L) :
    le (x.goL i) x :=
  le_of_lf ((num_iff.1 hx).2.1 i) hx (lf_goL x i)

theorem le_goR {x : G} (hx : IsNum x) (j : x.R) :
    le x (x.goR j) :=
  le_of_lf hx ((num_iff.1 hx).2.2 j) (lf_goR x j)

theorem add_mono_right (x : G) {y z : G}
    (h : lf y z) : lf (add x y) (add x z) :=
  lf_of_le_lf (add_comm_le x y)
    (lf_of_lf_le ((add_mono y z x).2 h)
      (add_comm_le z x))

-- 数と数の和は、数
theorem num_add (x : G) : ∀ y, IsNum x → IsNum y →
    IsNum (add x y) := by
  induction x with
  | mk α β a b iha ihb =>
    intro y
    induction y with
    | mk γ δ c d ihc ihd =>
      intro hx hy
      rw [num_add_iff]
      refine ⟨⟨fun i j => ?_, fun i j => ?_,
        fun i j => ?_, fun i j => ?_⟩,
        ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact (add_mono _ _ _).2 (hx.1 i j)
      · exact plus_lf.2 (.inr (.inr ⟨j,
          (add_mono _ _ _).1 (goL_le hx i)⟩))
      · exact lf_plus.2 (.inr (.inl ⟨i,
          (add_mono _ _ _).1 (le_goR hx j)⟩))
      · exact add_mono_right _ (hy.1 i j)
      · exact fun i => iha i _ (hx.2.1 i) hy
      · exact fun i => ihc i hx (hy.2.1 i)
      · exact fun j => ihb j _ (hx.2.2 j) hy
      · exact fun j => ihd j hx (hy.2.2 j)

-- 無限に大きい数と、無限に小さい数
def nat : ℕ → G
  | 0 => zero
  | n + 1 => ⟨Unit, Empty, fun _ => nat n, nofun⟩

def omega : G := ⟨ℕ, Empty, nat, nofun⟩

def tiny : ℕ → G
  | 0 => one
  | n + 1 =>
    ⟨Unit, Unit, fun _ => zero, fun _ => tiny n⟩

def eps : G := ⟨Unit, ℕ, fun _ => zero, tiny⟩

-- 左に 0、右に 3 を置くと、真ん中の 3/2 ではなく 1
example : eqv ⟨Unit, Unit, fun _ => zero,
    fun _ => nat 3⟩ one := by
  constructor <;>
    simp [le, both, row, zero, one, nat]

theorem num_nat (n : ℕ) : IsNum (nat n) := by
  induction n with
  | zero => exact num_zero
  | succ n ih =>
    exact ⟨fun _ => nofun, fun _ => ih, nofun⟩

theorem num_omega : IsNum omega :=
  ⟨fun _ => nofun, num_nat, nofun⟩

theorem nat_lt_omega (n : ℕ) :
    le (nat n) omega ∧ ¬ le omega (nat n) :=
  ⟨le_of_lf (num_nat n) num_omega (lf_goL omega n),
    nle_iff.2 (lf_goL omega n)⟩

theorem tiny_pos (n : ℕ) : lf zero (tiny n) := by
  cases n with
  | zero => exact lf_goL one ()
  | succ n => exact lf_goL (tiny (n + 1)) ()

theorem num_tiny (n : ℕ) : IsNum (tiny n) := by
  induction n with
  | zero => exact num_one
  | succ n ih =>
    exact ⟨fun _ _ => tiny_pos n,
      fun _ => num_zero, fun _ => ih⟩

theorem num_eps : IsNum eps :=
  ⟨fun _ n => tiny_pos n, fun _ => num_zero, num_tiny⟩

theorem eps_small (n : ℕ) :
    lf zero eps ∧ lf eps (tiny n) :=
  ⟨lf_goL eps (), lf_goR eps n⟩

-- tiny (n + 1) は、tiny n の半分
theorem tiny_add_tiny (n : ℕ) :
    eqv (add (tiny (n + 1)) (tiny (n + 1)))
      (tiny n) := by
  induction n with
  | zero => exact half_add_half
  | succ n ih =>
    have hlt := lf_goR (tiny (n + 2)) ()
    have hle := le_goR (num_tiny (n + 2)) ()
    have z := zero_plus (tiny (n + 2))
    have z' := zero_plus (tiny (n + 1))
    have small : lf (add zero (tiny (n + 2)))
        (tiny (n + 1)) := lf_of_le_lf z.1 hlt
    have big : lf (tiny (n + 1))
        (add (tiny (n + 1)) (tiny (n + 2))) :=
      lf_plus.2 (.inr (.inl ⟨(),
        le_chain z'.2 (add_comm_le _ _)⟩))
    constructor
    · rw [plus_le]
      refine ⟨fun _ => small, fun _ => ?_,
        fun _ => ?_⟩
      · exact lf_of_le_lf (add_comm_le _ _) small
      · exact plus_lf.2 (.inr (.inl ⟨(),
          le_chain (add_le_both (le_self _) hle)
            ih.1⟩))
    · rw [le_plus]
      refine ⟨fun _ => ?_, fun _ => big,
        fun _ => ?_⟩
      · exact lf_plus.2 (.inl ⟨(), le_chain
          (le_of_lf num_zero (num_tiny (n + 2))
            (tiny_pos (n + 2))) z.2⟩)
      · exact lf_of_lf_le big (add_comm_le _ _)

-- 同じとみなして、数の世界を作る
instance same : Setoid {x : G // IsNum x} where
  r x y := eqv x.1 y.1
  iseqv :=
    ⟨fun _ => ⟨le_self _, le_self _⟩,
      fun h => ⟨h.2, h.1⟩,
      fun h k =>
        ⟨le_chain h.1 k.1, le_chain k.2 h.2⟩⟩

def No : Type 1 := Quotient same

def noAdd : No → No → No :=
  Quotient.map₂
    (fun x y => ⟨add x.1 y.1,
      num_add x.1 y.1 x.2 y.2⟩)
    (fun _ _ h _ _ k =>
      ⟨add_le_both h.1 k.1, add_le_both h.2 k.2⟩)

def noLe : No → No → Prop :=
  Quotient.lift₂ (fun x y => le x.1 y.1)
    (fun _ _ _ _ h k => propext
      ⟨fun p => le_chain h.2 (le_chain p k.1),
        fun p => le_chain h.1 (le_chain p k.2)⟩)

def noHalf : No := ⟦⟨half, num_half⟩⟧

def noOne : No := ⟦⟨one, num_one⟩⟧

theorem no_half_add : noAdd noHalf noHalf = noOne :=
  Quotient.sound half_add_half

theorem no_total (x y : No) :
    noLe x y ∨ noLe y x := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact num_total (Subtype.prop _) (Subtype.prop _)

theorem no_antisymm {x y : No} (h1 : noLe x y)
    (h2 : noLe y x) : x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound ⟨h1, h2⟩

theorem no_assoc (x y z : No) :
    noAdd (noAdd x y) z = noAdd x (noAdd y z) := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  induction z using Quotient.inductionOn
  exact Quotient.sound (add_assoc_eqv _ _ _)

theorem no_comm (x y : No) :
    noAdd x y = noAdd y x := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound
    ⟨add_comm_le _ _, add_comm_le _ _⟩

end Games
