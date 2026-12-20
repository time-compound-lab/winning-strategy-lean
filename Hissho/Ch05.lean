import Mathlib

namespace Ch05

-- 陸は 0〜3、橋は 0〜6。橋の両端の陸
def ends : Fin 7 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 1), (0, 2), (0, 2),
    (0, 3), (1, 3), (2, 3)]

-- しらみつぶし：橋の順番を全部試す
def step (u : Fin 4) (e : Fin 7) : Option (Fin 4) :=
  if (ends e).1 = u then some (ends e).2
  else if (ends e).2 = u then some (ends e).1
  else none

def routes : ℕ → Fin 4 → List (Fin 7) → ℕ
  | 0, _, _ => 1
  | n + 1, u, l => (l.map fun e =>
      match step u e with
      | some v => routes n v (l.erase e)
      | none => 0).sum

#eval (List.finRange 4).map
  fun u => routes 7 u (List.finRange 7)
#eval (List.finRange 4).map
  fun u => routes 6 u ((List.finRange 7).erase 6)

-- 陸 x に、橋 e の端がいくつあるか
def touch (e : Fin 7) (x : Fin 4) : ℕ :=
  (if (ends e).1 = x then 1 else 0) +
  (if (ends e).2 = x then 1 else 0)

-- u から v への散歩。渡った橋の列を覚えておく
inductive Walk : Fin 4 → Fin 4 → List (Fin 7) → Prop
  | stop (u) : Walk u u []
  | go {u v w e l} :
      ends e = (u, v) ∨ ends e = (v, u) →
      Walk v w l → Walk u w (e :: l)

def used (l : List (Fin 7)) (x : Fin 4) : ℕ :=
  (l.map fun e => touch e x).sum

def isAt (u x : Fin 4) : ℕ := if u = x then 1 else 0

theorem touch_eq {e u v} (x : Fin 4)
    (h : ends e = (u, v) ∨ ends e = (v, u)) :
    touch e x = isAt u x + isAt v x := by
  unfold touch isAt
  rcases h with h | h <;> rw [h]
  simp only
  omega

theorem walk_parity {u v l} (h : Walk u v l)
    (x : Fin 4) :
    (used l x + isAt u x + isAt v x) % 2 = 0 := by
  induction h with
  | stop u => simp only [used, List.map_nil,
      List.sum_nil]; omega
  | @go u v w e l he _ ih =>
    have ht := touch_eq x he
    simp only [used, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem all_odd : ∀ x,
    used (List.finRange 7) x % 2 = 1 := by
  decide

theorem four_two : ∀ u v : Fin 4,
    ¬ ∀ x, x = u ∨ x = v := by
  decide

theorem konigsberg (u v : Fin 4) (l : List (Fin 7))
    (hl : l.Perm (List.finRange 7)) :
    ¬ Walk u v l := by
  intro h
  have key : ∀ x, x = u ∨ x = v := by
    intro x
    have h1 := walk_parity h x
    have h2 := all_odd x
    have h3 : used l x =
        used (List.finRange 7) x :=
      (hl.map _).sum_eq
    unfold isAt at h1
    by_contra! hx
    simp [hx.1.symm, hx.2.symm] at h1
    omega
  exact four_two u v key

#check @SimpleGraph.Walk.IsEulerian.card_odd_degree

-- 自分で書く：答え
theorem five_ends :
    used (List.finRange 7) 0 = 5 := by
  decide

end Ch05
