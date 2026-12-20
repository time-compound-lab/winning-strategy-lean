import Mathlib

namespace Ch04

-- 小さい盤（2×2、2×3）を全部調べる
def slide (w h : ℕ) (s : List ℕ) : List (List ℕ) :=
  let n := w * h
  let a := s.idxOf (n - 1)
  (List.range n).filterMap fun b =>
    if (a / w = b / w ∧ (a + 1 = b ∨ b + 1 = a)) ∨
        a + w = b ∨ b + w = a
    then some ((s.set a (s.getD b 0)).set b (n - 1))
    else none

def reach (w h : ℕ) : ℕ → List (List ℕ) →
    Std.HashSet (List ℕ) → ℕ
  | 0, _, seen => seen.size
  | _ + 1, [], seen => seen.size
  | k + 1, s :: rest, seen =>
    let new := (slide w h s).filter (!seen.contains ·)
    reach w h k (new ++ rest) (seen.insertMany new)

#eval reach 2 2 1000 [List.range 4] {List.range 4}
#eval reach 3 2 9999 [List.range 6] {List.range 6}

open Equiv

-- 盤：マス 0〜15 に、駒 0〜15 が載る。駒 15 が空き
abbrev Board := Perm (Fin 16)

def next (a b : Fin 16) : Prop :=
  (a.val / 4 = b.val / 4 ∧
    (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ∨
  (a.val + 4 = b.val ∨ b.val + 4 = a.val)

instance (a b : Fin 16) : Decidable (next a b) := by
  unfold next
  infer_instance

-- 空きの a と、隣の b の中身を入れ替える
inductive Move : Board → Board → Prop
  | mk (s : Board) (a b : Fin 16) :
      s a = 15 → next a b → Move s (s * swap a b)

def color (a : Fin 16) : ℤˣ :=
  (-1) ^ (a.val / 4 + a.val % 4)

-- 空きマスは、駒 15 のある所
def inv (s : Board) : ℤˣ :=
  Perm.sign s * color (s.symm 15)

theorem color_flip : ∀ a b : Fin 16, next a b →
    color b = -color a := by
  decide

theorem next_ne : ∀ a b : Fin 16, next a b →
    a ≠ b := by
  decide

theorem inv_move {s t : Board} (h : Move s t) :
    inv t = inv s := by
  obtain ⟨a, b, ha, hab⟩ := h
  have e1 : s.symm 15 = a := by
    rw [← ha, symm_apply_apply]
  have e2 : (s * swap a b).symm 15 = b := by
    rw [symm_apply_eq, Perm.mul_apply,
      swap_apply_right, ha]
  unfold inv
  rw [e1, e2, Perm.sign_mul,
    Perm.sign_swap (next_ne a b hab),
    color_flip a b hab]
  simp

theorem inv_path {s t : Board}
    (h : Relation.ReflTransGen Move s t) :
    inv t = inv s := by
  induction h with
  | refl => rfl
  | tail _ hm ih => rw [inv_move hm, ih]

-- 完成形は 1（どの駒も自分のマス）
theorem no_swap_14_15 :
    ¬ Relation.ReflTransGen Move
      1 (swap 13 14 : Board) := by
  intro h
  have h1 := inv_path h
  have e : (swap 13 14 : Board).symm 15 = 15 := by
    decide
  have e1 : (1 : Board).symm 15 = 15 := rfl
  unfold inv at h1
  rw [e, e1, Perm.sign_swap (by decide),
    Perm.sign_one] at h1
  revert h1
  decide

-- 自分で書く：答え
theorem two_moves {s t u : Board}
    (h1 : Move s t) (h2 : Move t u) :
    inv u = inv s := by
  rw [inv_move h2]
  exact inv_move h1

end Ch04
