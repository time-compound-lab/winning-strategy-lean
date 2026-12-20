import Mathlib

namespace Ch06

-- n 枚を、棒 a から棒 b へ。c は残りの棒
def hanoi : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | n + 1, a, b, c =>
    hanoi n a c b ++ [(a, b)] ++ hanoi n c b a

#eval hanoi 3 1 3 2
#eval (List.range 8).map fun n =>
  (hanoi n 1 3 2).length

theorem hanoi_length (n a b c : ℕ) :
    (hanoi n a b c).length + 1 = 2 ^ n := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih =>
    have h1 := ih a c b
    have h2 := ih c b a
    simp only [hanoi, List.length_append,
      List.length_singleton]
    rw [pow_succ]
    omega

-- 6.3 どんな手順でも
-- 盤面：大きい円盤から順に、載っている棒を並べた列
abbrev Pegs := List (Fin 3)

def all (n : ℕ) (c : Fin 3) : Pegs :=
  List.replicate n c

inductive Move : Pegs → Pegs → Prop
  | big {a b c : Fin 3} (n : ℕ) :
      a ≠ b → a ≠ c → b ≠ c →
      Move (a :: all n c) (b :: all n c)
  | small {a : Fin 3} {s t : Pegs} :
      Move s t → Move (a :: s) (a :: t)

inductive Steps : ℕ → Pegs → Pegs → Prop
  | refl (s) : Steps 0 s s
  | step {k s t u} :
      Move s t → Steps k t u → Steps (k + 1) s u

theorem Steps.trans {j k s t u} (h : Steps j s t)
    (h2 : Steps k t u) : Steps (j + k) s u := by
  induction h with
  | refl s => simpa using h2
  | @step j _ _ _ m _ ih =>
    have := Steps.step m (ih h2)
    rwa [show j + 1 + k = j + k + 1 by omega]

theorem Steps.under {k s t} (a : Fin 3)
    (h : Steps k s t) :
    Steps k (a :: s) (a :: t) := by
  induction h with
  | refl s => exact .refl _
  | step m _ ih => exact .step (.small m) ih

theorem enough (n : ℕ) : ∀ a b : Fin 3, a ≠ b →
    ∃ k, k + 1 = 2 ^ n ∧
      Steps k (all n a) (all n b) := by
  induction n with
  | zero => exact fun a b _ => ⟨0, rfl, .refl _⟩
  | succ n ih =>
    intro a b hab
    obtain ⟨c, hac, hbc⟩ :
        ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
      revert a b
      decide
    obtain ⟨k1, e1, h1⟩ := ih a c hac
    obtain ⟨k2, e2, h2⟩ := ih c b hbc.symm
    refine ⟨k1 + (k2 + 1), ?_, ?_⟩
    · rw [pow_succ]; omega
    · exact (h1.under a).trans
        (.step (.big n hab hac hbc) (h2.under b))

-- 最初に大きい円盤が動く所で切る
theorem first {a b : Fin 3} {k : ℕ} {s t : Pegs}
    (h : Steps k (a :: s) (b :: t)) :
    (a = b ∧ Steps k s t) ∨
    ∃ k1 k2 c d m, a ≠ c ∧ d ≠ c ∧ k1 + 1 + k2 = k ∧
      Steps k1 s (all m c) ∧
      Steps k2 (d :: all m c) (b :: t) := by
  generalize hx : a :: s = x at h
  generalize hy : b :: t = y at h
  induction h generalizing a s with
  | refl _ =>
    subst hx
    injection hy with h1 h2
    subst h1 h2
    exact .inl ⟨rfl, .refl _⟩
  | @step k _ _ _ m hs ih =>
    subst hx
    cases m with
    | @big _ d c m hab hac hbc =>
      subst hy
      exact .inr ⟨0, k, c, d, m, hac, hbc,
        by omega, .refl _, hs⟩
    | small m =>
      rcases ih rfl hy with ⟨rfl, h⟩ |
        ⟨k1, k2, c, d, n, h1, h2, e, h3, h4⟩
      · exact .inl ⟨rfl, .step m h⟩
      · exact .inr ⟨k1 + 1, k2, c, d, n, h1, h2,
          by omega, .step m h3, h4⟩

-- 最後に大きい円盤が動いた後だけを見る
theorem last {a b : Fin 3} {k : ℕ} {s t : Pegs}
    (h : Steps k (a :: s) (b :: t)) :
    (a = b ∧ Steps k s t) ∨
    ∃ j c m, j < k ∧ c ≠ b ∧
      Steps j (all m c) t := by
  generalize hx : a :: s = x at h
  generalize hy : b :: t = y at h
  induction h generalizing a s with
  | refl _ =>
    subst hx
    injection hy with h1 h2
    subst h1 h2
    exact .inl ⟨rfl, .refl _⟩
  | @step k _ _ _ m hs ih =>
    subst hx
    cases m with
    | @big _ d c m hab hac hbc =>
      rcases ih rfl hy with ⟨rfl, h⟩ |
        ⟨j, c', m', h1, h2, h3⟩
      · exact .inr ⟨k, c, m, by omega,
          hbc.symm, h⟩
      · exact .inr ⟨j, c', m', by omega, h2, h3⟩
    | small m =>
      rcases ih rfl hy with ⟨rfl, h⟩ |
        ⟨j, c', m', h1, h2, h3⟩
      · exact .inl ⟨rfl, .step m h⟩
      · exact .inr ⟨j, c', m', by omega, h2, h3⟩

theorem move_length {s t} (m : Move s t) :
    s.length = t.length := by
  induction m with
  | big n => simp [all]
  | small _ ih => simpa using ih

theorem same_length {k s t} (h : Steps k s t) :
    s.length = t.length := by
  induction h with
  | refl s => rfl
  | step m _ ih => rw [move_length m, ih]

theorem needed (n : ℕ) : ∀ (a b : Fin 3) (k : ℕ),
    a ≠ b → Steps k (all n a) (all n b) →
    2 ^ n ≤ k + 1 := by
  induction n with
  | zero => intro a b k _ _; simp
  | succ n ih =>
    intro a b k hab h
    rcases first h with ⟨e, -⟩ |
      ⟨k1, k2, c, d, m, hac, hdc, e, h1, h2⟩
    · exact absurd e hab
    have hm : n = m := by
      simpa [all] using same_length h1
    subst hm
    have l1 := ih a c k1 hac h1
    have l2 : 2 ^ n ≤ k2 + 1 := by
      rcases last h2 with ⟨rfl, h3⟩ |
        ⟨j, c', m, hj, hc, h3⟩
      · exact ih c d k2 hdc.symm h3
      · have hm : m = n := by
          simpa [all] using same_length h3
        subst hm
        have := ih c' b j hc h3
        omega
    rw [pow_succ]
    omega

-- 自分で書く：答え
theorem seven_disks (k : ℕ)
    (h : Steps k (all 7 0) (all 7 2)) :
    127 ≤ k := by
  have h1 := needed 7 0 2 k (by decide) h
  omega

end Ch06
