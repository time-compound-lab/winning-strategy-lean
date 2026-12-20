import Mathlib

namespace Ch03

abbrev Cell := ℕ × ℕ

-- 盤から、左上のマスを探してドミノを置く
def count : ℕ → List Cell → ℕ
  | 0, s => if s = [] then 1 else 0
  | _ + 1, [] => 1
  | n + 1, (i, j) :: s =>
    (if (i, j + 1) ∈ s
      then count n (s.erase (i, j + 1)) else 0) +
    (if (i + 1, j) ∈ s
      then count n (s.erase (i + 1, j)) else 0)

def grid (n : ℕ) : List Cell :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j => (i, j)

def cut (n : ℕ) : List Cell :=
  ((grid n).erase (0, 0)).erase (n - 1, n - 1)

#eval count 8 (grid 4)
#eval count 8 (cut 4)
#eval count 18 (grid 6)
#eval count 18 (cut 6)

def black (c : Cell) : Bool := (c.1 + c.2) % 2 = 0

def next (c d : Cell) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨
  (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

theorem next_color {c d : Cell} (h : next c d) :
    black d = !black c := by
  unfold next at h
  unfold black
  by_cases h1 : (c.1 + c.2) % 2 = 0
  · have : (d.1 + d.2) % 2 ≠ 0 := by omega
    simp [h1, this]
  · have : (d.1 + d.2) % 2 = 0 := by omega
    simp [h1, this]

structure Tiling (B : Finset Cell) where
  mate : Cell → Cell
  mem : ∀ c ∈ B, mate c ∈ B
  back : ∀ c ∈ B, mate (mate c) = c
  adj : ∀ c ∈ B, next c (mate c)

theorem same_count {B : Finset Cell}
    (T : Tiling B) :
    (B.filter (fun c => black c = true)).card =
    (B.filter (fun c => black c = false)).card := by
  apply Finset.card_bij' (fun c _ => T.mate c)
    (fun c _ => T.mate c)
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨T.mem c hc.1, ?_⟩
    rw [next_color (T.adj c hc.1), hc.2]
    rfl
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨T.mem c hc.1, ?_⟩
    rw [next_color (T.adj c hc.1), hc.2]
    rfl
  · intro c hc
    exact T.back c (Finset.mem_filter.1 hc).1
  · intro c hc
    exact T.back c (Finset.mem_filter.1 hc).1

def board (n : ℕ) : Finset Cell :=
  ((Finset.range n ×ˢ Finset.range n).erase
    (0, 0)).erase (n - 1, n - 1)

theorem chess : IsEmpty (Tiling (board 8)) := by
  constructor
  intro T
  have h := same_count T
  revert h
  decide

-- 3.6 大きさによらない証明
theorem full_diff (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n),
    ∑ j ∈ Finset.range (2 * n),
      (if black (i, j) then (1 : ℤ) else -1) = 0 := by
  have row : ∀ i m, ∑ j ∈ Finset.range (2 * m),
      (if black (i, j) then (1 : ℤ) else -1) = 0 := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      unfold black
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · have h1 : (2 * k + 2 * m) % 2 = 0 := by omega
        have h2 : (2 * k + (2 * m + 1)) % 2 ≠ 0 := by
          omega
        simp only [h1, h2]
        simp
      · have h1 : (2 * k + 1 + 2 * m) % 2 ≠ 0 := by
          omega
        have h2 :
            (2 * k + 1 + (2 * m + 1)) % 2 = 0 := by
          omega
        simp only [h1, h2]
        simp
  simp [row]

theorem chess_all (n : ℕ) (hn : 0 < n) :
    IsEmpty (Tiling (board (2 * n))) := by
  constructor
  intro T
  have h := same_count T
  have hd : ∑ c ∈ board (2 * n),
      (if black c then (1 : ℤ) else -1) = 0 := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, Bool.not_eq_true]
    rw [h]
    simp
  have hf := full_diff n
  rw [← Finset.sum_product'] at hf
  unfold board at hd
  rw [Finset.sum_erase_eq_sub,
    Finset.sum_erase_eq_sub, hf] at hd
  · have h1 :
        black (2 * n - 1, 2 * n - 1) = true := by
      unfold black
      simp
      omega
    have h0 : black (0, 0) = true := rfl
    rw [h1, h0] at hd
    norm_num at hd
  · simp [hn]
  · simp
    omega

-- 数が合っても敷けない盤
def bad : List Cell :=
  (((((grid 4).erase (0, 1)).erase (1, 0)).erase
    (3, 3)).erase (2, 2))

#eval (bad.countP black, bad.countP (!black ·))
#eval count 6 bad

-- 自分で書く：答え
theorem two_steps {c d e : Cell}
    (h1 : next c d) (h2 : next d e) :
    black e = black c := by
  rw [next_color h2, next_color h1]
  simp

end Ch03
