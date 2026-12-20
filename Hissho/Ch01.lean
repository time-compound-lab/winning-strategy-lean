import Mathlib

namespace Ch01

example : ∀ f : Fin 3 → Fin 2,
    ∃ i j, i ≠ j ∧ f i = f j := by
  decide

example : ¬ ∀ f : Fin 2 → Fin 2,
    ∃ i j, i ≠ j ∧ f i = f j := by
  decide

-- 巣が一つ、鳩が二羽
example (f : ℕ → ℕ) (h : ∀ i < 2, f i < 1) :
    f 0 = f 1 := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  omega

-- 自分で書く：答え
-- 巣が二つ、鳩が三羽
example (f : ℕ → ℕ) (h : ∀ i < 3, f i < 2) :
    f 0 = f 1 ∨ f 1 = f 2 ∨ f 0 = f 2 := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 : f 2 < 2 := h 2 (by omega)
  omega

theorem pigeon (n : ℕ) : ∀ f : ℕ → ℕ,
    (∀ i < n + 1, f i < n) →
    ∃ i j, i < j ∧ j < n + 1 ∧ f i = f j := by
  induction n with
  | zero =>
    intro f h
    have := h 0 (by omega)
    omega
  | succ n ih =>
    intro f h
    by_cases hs : ∃ i < n + 1, f i = f (n + 1)
    · obtain ⟨i, hi, e⟩ := hs
      exact ⟨i, n + 1, hi, by omega, e⟩
    · push Not at hs
      -- 巣 n にいる鳩を、最後の鳩の巣へ移す
      let g : ℕ → ℕ := fun i =>
        if f i = n then f (n + 1) else f i
      have hg : ∀ i < n + 1, g i < n := by
        intro i hi
        have h1 := h i (by omega)
        have h2 := h (n + 1) (by omega)
        have h3 := hs i hi
        simp only [g]
        split_ifs <;> omega
      obtain ⟨i, j, hij, hj, e⟩ := ih g hg
      refine ⟨i, j, hij, by omega, ?_⟩
      have h3 := hs i (by omega)
      have h4 := hs j hj
      simp only [g] at e
      split_ifs at e <;> omega

theorem same_rem (n : ℕ) (a : ℕ → ℕ) (hn : 0 < n) :
    ∃ i j, i < j ∧ j < n + 1 ∧
      a i % n = a j % n :=
  pigeon n (fun i => a i % n)
    (fun _ _ => Nat.mod_lt _ hn)

-- 1.5 約数
theorem odd_part (a : ℕ) : 0 < a →
    ∃ k m, a = 2 ^ k * (2 * m + 1) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    rcases Nat.even_or_odd' a with ⟨b, hb | hb⟩
    · obtain ⟨k, m, h⟩ :=
        ih b (by omega) (by omega)
      exact ⟨k + 1, m, by rw [hb, h]; ring⟩
    · exact ⟨0, b, by rw [hb]; ring⟩

theorem same_odd {a b k l m : ℕ}
    (ha : a = 2 ^ k * (2 * m + 1))
    (hb : b = 2 ^ l * (2 * m + 1)) :
    a ∣ b ∨ b ∣ a := by
  rcases le_total k l with h | h
  · left
    rw [ha, hb]
    exact mul_dvd_mul_right (pow_dvd_pow 2 h) _
  · right
    rw [ha, hb]
    exact mul_dvd_mul_right (pow_dvd_pow 2 h) _

theorem exists_dvd (n : ℕ) (a : ℕ → ℕ)
    (h : ∀ i < n + 1, 0 < a i ∧ a i ≤ 2 * n) :
    ∃ i j, i < j ∧ j < n + 1 ∧
      (a i ∣ a j ∨ a j ∣ a i) := by
  have key : ∀ i, ∃ m, i < n + 1 →
      m < n ∧ ∃ k, a i = 2 ^ k * (2 * m + 1) := by
    intro i
    by_cases hi : i < n + 1
    · obtain ⟨h0, h1⟩ := h i hi
      obtain ⟨k, m, e⟩ := odd_part (a i) h0
      refine ⟨m, fun _ => ⟨?_, k, e⟩⟩
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using key
  obtain ⟨i, j, hij, hj, e⟩ :=
    pigeon n f (fun i hi => (hf i hi).1)
  obtain ⟨-, k, hk⟩ := hf i (by omega)
  obtain ⟨-, l, hl⟩ := hf j hj
  rw [← e] at hl
  exact ⟨i, j, hij, hj, same_odd hk hl⟩

#check @Fintype.exists_ne_map_eq_of_card_lt

end Ch01
