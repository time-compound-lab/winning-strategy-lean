import Mathlib

namespace Ch10

inductive Win {P : Type*} (move : P → P → Prop) :
    P → Prop
  | mk {p q : P} : move p q →
      (∀ r, move q r → Win move r) → Win move p

def Lose {P : Type*} (move : P → P → Prop)
    (p : P) : Prop :=
  ∀ q, move p q → Win move q

theorem zermelo {P : Type*} {move : P → P → Prop}
    (wf : WellFounded (fun q p => move p q))
    (p : P) : Win move p ∨ Lose move p := by
  induction p using wf.induction with
  | _ p ih =>
    by_cases h : ∃ q, move p q ∧ Lose move q
    · obtain ⟨q, m, hq⟩ := h
      exact .inl (.mk m hq)
    · right
      intro q m
      rcases ih q m with hw | hl
      · exact hw
      · exact absurd ⟨q, m, hl⟩ h

-- 終わらないゲームでは、どちらにも必勝法がない
def Loop (_ _ : Unit) : Prop := True

theorem no_win (u : Unit) : ¬ Win Loop u := by
  intro h
  induction h with
  | mk _ _ ih => exact ih () trivial

theorem no_lose (u : Unit) : ¬ Lose Loop u :=
  fun h => no_win u (h u trivial)

-- チョンプ：マス c を選ぶと、c の右上が全部消える
abbrev Choco := Finset (ℕ × ℕ)

def bite (s : Choco) (c : ℕ × ℕ) : Choco :=
  s.filter fun d => ¬ (c.1 ≤ d.1 ∧ c.2 ≤ d.2)

-- 毒の (0, 0) は選べない
def Chomp (s t : Choco) : Prop :=
  ∃ c ∈ s, c ≠ (0, 0) ∧ t = bite s c

theorem chomp_wf :
    WellFounded (fun t s => Chomp s t) := by
  apply Subrelation.wf (r := fun t s : Choco =>
    t.card < s.card) ?_ (measure Finset.card).wf
  rintro _ s ⟨c, hc, -, rfl⟩
  apply Finset.card_lt_card
  refine Finset.filter_ssubset.2 ⟨c, hc, ?_⟩
  simp

def bar (m n : ℕ) : Choco :=
  Finset.range (m + 1) ×ˢ Finset.range (n + 1)

theorem bite_corner (m n : ℕ) (c : ℕ × ℕ)
    (hc : c ∈ bar m n) :
    bite (bite (bar m n) (m, n)) c =
      bite (bar m n) c := by
  simp only [bar, Finset.mem_product,
    Finset.mem_range] at hc
  ext d
  simp only [bite, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    intro h
    exact h2 ⟨by omega, by omega⟩

theorem first_player_wins (m n : ℕ)
    (h : (m, n) ≠ (0, 0)) :
    Win Chomp (bar m n) := by
  rcases zermelo chomp_wf (bar m n) with hw | hl
  · exact hw
  -- 先手が負けると仮定して、角を食べてみる
  have corner : (m, n) ∈ bar m n := by
    simp [bar]
  have h1 : Win Chomp (bite (bar m n) (m, n)) :=
    hl _ ⟨(m, n), corner, h, rfl⟩
  obtain ⟨⟨c, hc, hc0, e⟩, h2⟩ := h1
  have hc' : c ∈ bar m n :=
    (Finset.mem_filter.1 hc).1
  rw [bite_corner m n c hc'] at e
  -- 相手の手を、最初から自分が打つ
  exact .mk ⟨c, hc', hc0, e⟩ h2

#print axioms first_player_wins

-- 相手の番。σ のとおりに返せば、最後まで負けない
inductive Follow {P : Type*} (move : P → P → Prop)
    (σ : P → P) : P → Prop
  | mk {q : P} :
      (∀ r, move q r → move r (σ r)) →
      (∀ r, move q r → Follow move σ (σ r)) →
      Follow move σ q

-- 勝ち局面には、必勝法という関数がある
theorem has_strategy {P : Type*}
    {move : P → P → Prop}
    (wf : WellFounded (fun q p => move p q)) :
    ∃ σ : P → P, ∀ p, Win move p →
      move p (σ p) ∧ Follow move σ (σ p) := by
  have pick : ∀ p, ∃ q, Win move p →
      move p q ∧ Lose move q := by
    intro p
    by_cases h : Win move p
    · obtain ⟨m, hl⟩ := h
      exact ⟨_, fun _ => ⟨m, hl⟩⟩
    · exact ⟨p, fun hw => absurd hw h⟩
  choose σ hσ using pick
  have key : ∀ p, (Lose move p → Follow move σ p) ∧
      (Win move p → Follow move σ (σ p)) := by
    intro p
    induction p using wf.induction with
    | _ p ih =>
      constructor
      · intro hl
        exact .mk (fun r m => (hσ r (hl r m)).1)
          (fun r m => (ih r m).2 (hl r m))
      · intro hw
        obtain ⟨m, hl⟩ := hσ p hw
        exact (ih _ m).1 hl
  exact ⟨σ, fun p hw => ⟨(hσ p hw).1, (key p).2 hw⟩⟩

-- チョンプにも、必勝法という関数がある
theorem chomp_strategy :
    ∃ σ : Choco → Choco, ∀ m n, (m, n) ≠ (0, 0) →
      Chomp (bar m n) (σ (bar m n)) ∧
      Follow Chomp σ (σ (bar m n)) := by
  obtain ⟨σ, h⟩ := has_strategy chomp_wf
  exact ⟨σ, fun m n hn =>
    h _ (first_player_wins m n hn)⟩

-- しらみつぶしで、勝てる最初の一手を探す
-- 盤は、各行に残っているマスの数の列
def eat (s : List ℕ) (i j : ℕ) : List ℕ :=
  s.zipIdx.map fun (a, k) =>
    if i ≤ k then min a j else a

def moves (s : List ℕ) :
    List ((ℕ × ℕ) × List ℕ) :=
  s.zipIdx.flatMap fun (a, i) =>
    ((List.range a).filter fun j =>
      (i, j) ≠ (0, 0)).map fun j =>
        ((i + 1, j + 1), eat s i j)

def wins : ℕ → List ℕ → Bool
  | 0, _ => false
  | n + 1, s => (moves s).any fun m => !wins n m.2

def firsts (m n : ℕ) : List (ℕ × ℕ) :=
  ((moves (List.replicate m n)).filter
    fun x => !wins (m * n) x.2).map Prod.fst

#eval firsts 2 5
#eval firsts 3 3
#eval firsts 3 4
#eval firsts 3 5

-- 自分で書く：答え
-- 8×8 の板
theorem win_8_8 : Win Chomp (bar 7 7) := by
  exact first_player_wins 7 7 (by decide)

end Ch10
