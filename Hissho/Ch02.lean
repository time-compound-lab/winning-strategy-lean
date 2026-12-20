import Mathlib

namespace Ch02

-- 五角形：隣どうしだけが知り合い
def penta (a b : Fin 5) : Bool :=
  b = a + 1 || a = b + 1

theorem five_fails :
    (∀ a b, penta a b = penta b a) ∧
    ¬ ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      penta a b = penta b c ∧
      penta b c = penta a c := by
  decide

theorem three_same : ∀ f : Fin 5 → Bool,
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      f a = f b ∧ f b = f c := by
  decide

theorem triangle (x y z : Bool) (c : Bool) :
    (x = c ∨ y = c ∨ z = c) ∨
    (x = y ∧ y = z) := by
  revert x y z c
  decide

theorem party (k : Fin 6 → Fin 6 → Bool) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      k a b = k b c ∧ k b c = k a c := by
  obtain ⟨a, b, c, hab, hbc, hac, e1, e2⟩ :=
    three_same (fun i => k 0 i.succ)
  have nz : ∀ i : Fin 5, (0 : Fin 6) ≠ i.succ :=
    fun i => (Fin.succ_ne_zero i).symm
  have inj : ∀ {i j : Fin 5},
      i ≠ j → i.succ ≠ j.succ :=
    fun h e => h (Fin.succ_injective _ e)
  rcases triangle (k a.succ b.succ)
      (k b.succ c.succ) (k a.succ c.succ)
      (k 0 a.succ) with (h | h | h) | ⟨h1, h2⟩
  · exact ⟨0, a.succ, b.succ, nz a, inj hab, nz b,
      h.symm, by rw [h, e1]⟩
  · exact ⟨0, b.succ, c.succ, nz b, inj hbc, nz c,
      by rw [h, e1], by rw [h, e1, e2]⟩
  · exact ⟨0, a.succ, c.succ, nz a, inj hac, nz c,
      h.symm, by rw [h, e1, e2]⟩
  · exact ⟨a.succ, b.succ, c.succ,
      inj hab, inj hbc, inj hac, h1, h2⟩

-- 線の番号：n 人の中の 2 人組を並べる
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun b =>
    (List.range b).map fun a => (a, b)

-- 塗り方 s で、同じ色の三角形があるか
def mono (n s : ℕ) : Bool :=
  let ps := pairs n
  let col := fun a b => s.testBit (ps.idxOf (a, b))
  ps.any fun (a, b) => (List.range a).any fun c =>
    col a b == col c a && col a b == col c b

#eval (pairs 6).length
#eval ((List.range (2 ^ 10)).filter
  fun s => !mono 5 s).length
#eval ((List.range (2 ^ 15)).filter
  fun s => !mono 6 s).length

-- 自分で書く：答え
example : ∃ a b c : Bool, ¬ (a = b ∧ b = c) := by
  use true, true, false
  decide

end Ch02
