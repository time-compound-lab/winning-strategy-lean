import Mathlib

namespace Ishi

-- 石の列：true が黒（黒さん）、false が白（白さん）
abbrev Row := List Bool

def sgn (c : Bool) : ℚ := if c then 1 else -1

-- 色が変わった後：一つ先へ行くごとに、重さが半分
def tail : ℚ → Row → ℚ
  | _, [] => 0
  | w, c :: s => sgn c * w + tail (w / 2) s

-- 列の数：同じ色の間は 1 ずつ、色が変わったら 1/2 から
def val : Row → ℚ
  | [] => 0
  | [c] => sgn c
  | c :: d :: s =>
    if c = d then sgn c + val (d :: s)
    else sgn c + tail (1 / 2) (d :: s)

-- c の人が、自分の石を一つ取る。その先も、全部なくなる
def Take (c : Bool) (s t : Row) : Prop :=
  ∃ i, s[i]? = some c ∧ t = s.take i

theorem sgn_mul (c : Bool) : sgn c * sgn c = 1 := by
  cases c <;> norm_num [sgn]

theorem sgn_not (c : Bool) : sgn (!c) = -sgn c := by
  cases c <;> norm_num [sgn]

theorem ne_not {c d : Bool} (h : c ≠ d) : d = !c := by
  cases c <;> cases d <;> simp_all

-- 半分ずつ足しても、はじめの重さの 2 倍には届かない
theorem tail_lt (c : Bool) (s : Row) :
    ∀ w > 0, sgn c * tail w s < 2 * w := by
  induction s with
  | nil => intro w h; simpa [tail] using h
  | cons d s ih =>
    intro w h
    have := ih (w / 2) (by linarith)
    have e : sgn c * tail w (d :: s)
        = sgn c * sgn d * w + sgn c * tail (w / 2) s := by
      simp only [tail]; ring
    rw [e]
    have : sgn c * sgn d ≤ 1 := by
      cases c <;> cases d <;> norm_num [sgn]
    nlinarith

theorem tail_gt (c : Bool) (s : Row) (w : ℚ) (h : w > 0) :
    -(2 * w) < sgn c * tail w s := by
  have := tail_lt (!c) s w h
  rw [sgn_not] at this
  linarith

-- 打つと損をする（色が変わった後の所）
theorem tail_loss (c : Bool) (s : Row) : ∀ w > 0, ∀ i,
    s[i]? = some c →
    sgn c * tail w (s.take i) < sgn c * tail w s := by
  induction s with
  | nil => intro w _ i h; simp at h
  | cons d s ih =>
    intro w h i hi
    cases i with
    | zero =>
      simp at hi
      subst hi
      have := tail_gt d s (w / 2) (by linarith)
      simp only [List.take_zero, tail, mul_add, ← mul_assoc,
        sgn_mul]
      linarith
    | succ i =>
      have := ih (w / 2) (by linarith) i (by simpa using hi)
      simp only [List.take_succ_cons, tail, mul_add]
      linarith

theorem val_same (c : Bool) (s : Row)
    (h : ∀ d ∈ s.head?, d = c) : val (c :: s) = sgn c + val s := by
  cases s with
  | nil => simp [val]
  | cons d s =>
    have : c = d := (h d (by simp)).symm
    simp [val, this]

theorem val_turn (c : Bool) (s : Row)
    (h : ∀ d ∈ s.head?, d ≠ c) :
    val (c :: s) = sgn c + tail (1 / 2) s := by
  cases s with
  | nil => simp [val, tail]
  | cons d s =>
    have : c ≠ d := (h d (by simp)).symm
    simp [val, this]

theorem head_cases (c : Bool) (s : Row) :
    (∀ d ∈ s.head?, d = c) ∨ (∀ d ∈ s.head?, d ≠ c) := by
  cases s with
  | nil => simp
  | cons d s => by_cases h : d = c <;> simp [h]

theorem head_take {p : Bool → Prop} {s : Row} (i : ℕ)
    (h : ∀ d ∈ s.head?, p d) : ∀ d ∈ (s.take i).head?, p d := by
  cases i with
  | zero => simp
  | succ i => cases s <;> simpa using h

-- 端の石の色が、列の得の向きを決める
theorem val_pos (c : Bool) (s : Row) :
    0 < sgn c * val (c :: s) := by
  induction s with
  | nil => simp [val, sgn_mul]
  | cons d s ih =>
    rcases head_cases c (d :: s) with h | h
    · obtain rfl : d = c := h d (by simp)
      rw [val_same d _ h, mul_add, sgn_mul]
      linarith
    · rw [val_turn c _ h, mul_add, sgn_mul]
      have := tail_gt c (d :: s) (1 / 2) (by norm_num)
      linarith

-- 打つと損をする
theorem loss (c : Bool) (s : Row) : ∀ i, s[i]? = some c →
    sgn c * val (s.take i) < sgn c * val s := by
  induction s with
  | nil => intro i h; simp at h
  | cons d s ih =>
    intro i hi
    cases i with
    | zero =>
      simp at hi
      subst hi
      simpa [val] using val_pos d s
    | succ i =>
      have hi' : s[i]? = some c := by simpa using hi
      rw [List.take_succ_cons]
      rcases head_cases d s with h | h
      · rw [val_same d _ h, val_same d _ (head_take i h)]
        have := ih i hi'
        linarith
      · rw [val_turn d _ h, val_turn d _ (head_take i h)]
        have := tail_loss c s (1 / 2) (by norm_num) i hi'
        linarith

-- しっぽの重さ u ちょうどだけ損をする手（色が変わった後の所）
theorem tail_tip (c : Bool) (s : Row) : ∀ w, s ≠ [] →
    (∃ i, s[i]? = some c ∧ sgn c * tail w s
      = sgn c * tail w (s.take i) + w / 2 ^ (s.length - 1)) ∨
    ((∀ d ∈ s, d ≠ c) ∧ sgn c * tail w s
      = -(2 * w - w / 2 ^ (s.length - 1))) := by
  induction s with
  | nil => intro w h; exact absurd rfl h
  | cons d s ih =>
    intro w _
    by_cases hs : s = []
    · subst hs
      by_cases h : d = c
      · left; exact ⟨0, by simp [h], by simp [tail, h, ← mul_assoc, sgn_mul]⟩
      · right
        refine ⟨by simpa using h, ?_⟩
        rw [ne_not (Ne.symm h)]
        simp only [tail, sgn_not, List.length_singleton]
        have := sgn_mul c
        linear_combination (-w) * this
    · have hl : s.length = s.length - 1 + 1 := by
        have := List.length_pos_iff.mpr hs
        omega
      have e : w / 2 / 2 ^ (s.length - 1)
          = w / 2 ^ ((d :: s).length - 1) := by
        rw [List.length_cons, Nat.add_sub_cancel, div_div,
          ← pow_succ', ← hl]
      rcases ih (w / 2) hs with ⟨i, hi, h⟩ | ⟨ha, h⟩
      · left
        refine ⟨i + 1, by simpa using hi, ?_⟩
        rw [e] at h
        simp only [List.take_succ_cons, tail, mul_add]
        linarith
      · rw [e] at h
        by_cases hd : d = c
        · left
          refine ⟨0, by simp [hd], ?_⟩
          subst hd
          simp only [List.take_zero, tail, mul_add, ← mul_assoc,
            sgn_mul]
          linarith
        · right
          refine ⟨by simpa [hd] using ha, ?_⟩
          have hc := ne_not (Ne.symm hd)
          simp only [tail, mul_add]
          rw [h, hc, sgn_not]
          linear_combination (-w) * sgn_mul c

theorem tail_int (s : Row) : ∀ k : ℕ, ∃ z : ℤ,
    tail (1 / 2 ^ (k + 1)) s = z / 2 ^ (k + s.length) := by
  induction s with
  | nil => intro k; exact ⟨0, by simp [tail]⟩
  | cons c s ih =>
    intro k
    obtain ⟨z, hz⟩ := ih (k + 1)
    refine ⟨(if c then 1 else -1) * 2 ^ s.length + z, ?_⟩
    have e : (1 : ℚ) / 2 ^ (k + 1) / 2 = 1 / 2 ^ (k + 1 + 1) := by
      rw [div_div, ← pow_succ]
    rw [tail, e, hz, List.length_cons,
      show k + (s.length + 1) = k + 1 + s.length by ring]
    push_cast
    rw [add_div, pow_add _ (k + 1), mul_div_mul_right _ _ (by positivity)]
    cases c <;> simp [sgn] <;> ring

-- どの列にも、しっぽの重さ 1/2^k ちょうどだけ損をする手がある
-- （k = 0 は、一色だけの列。その色の人だけが打てる）
theorem tip (s : Row) (hs : s ≠ []) : ∃ k : ℕ,
    (∃ z : ℤ, val s = z / 2 ^ k) ∧
    ∀ c, (0 < k ∨ 0 < sgn c * val s) → ∃ i, s[i]? = some c ∧
      sgn c * val s = sgn c * val (s.take i) + 1 / 2 ^ k := by
  induction s with
  | nil => exact absurd rfl hs
  | cons d s ih =>
    by_cases h0 : s = []
    · subst h0
      refine ⟨0, ⟨if d then 1 else -1, by cases d <;> simp [val, sgn]⟩, ?_⟩
      intro c h
      have : d = c := by
        by_contra hd
        rw [ne_not (Ne.symm hd)] at h
        simp only [val, sgn_not] at h
        have := sgn_mul c
        rcases h with h | h
        · omega
        · linarith
      subst this
      exact ⟨0, by simp, by simp [val, sgn_mul]⟩
    · rcases head_cases d s with h | h
      · obtain ⟨k, ⟨z, hz⟩, hk⟩ := ih h0
        refine ⟨k, ⟨(if d then 1 else -1) * 2 ^ k + z, ?_⟩, ?_⟩
        · rw [val_same d _ h, hz]
          cases d <;> simp [sgn] <;> field_simp
        · intro c hc
          have : 0 < k ∨ 0 < sgn c * val s := by
            rcases hc with hc | hc
            · exact Or.inl hc
            · obtain ⟨e, s', rfl⟩ := List.exists_cons_of_ne_nil h0
              obtain rfl : e = d := h e (by simp)
              by_cases he : e = c
              · subst he; exact Or.inr (val_pos e s')
              · exfalso
                have := val_pos e (e :: s')
                rw [ne_not (Ne.symm he), sgn_not] at this
                rw [ne_not (Ne.symm he)] at hc
                linarith
          obtain ⟨i, hi, e⟩ := hk c this
          refine ⟨i + 1, by simpa using hi, ?_⟩
          rw [List.take_succ_cons, val_same d _ h,
            val_same d _ (head_take i h)]
          linarith
      · refine ⟨s.length, ?_, ?_⟩
        · obtain ⟨z, hz⟩ := tail_int s 0
          refine ⟨(if d then 1 else -1) * 2 ^ s.length + z, ?_⟩
          rw [val_turn d _ h]
          simp only [zero_add, pow_one] at hz
          rw [hz]
          cases d <;> simp [sgn] <;> field_simp
        · intro c _
          have hl : s.length = s.length - 1 + 1 := by
            have := List.length_pos_iff.mpr h0
            omega
          have e : (1 : ℚ) / 2 / 2 ^ (s.length - 1)
              = 1 / 2 ^ s.length := by
            rw [div_div, ← pow_succ', ← hl]
          rcases tail_tip c s (1 / 2) h0 with ⟨i, hi, h1⟩ | ⟨ha, h1⟩
          · refine ⟨i + 1, by simpa using hi, ?_⟩
            rw [List.take_succ_cons, val_turn d _ h,
              val_turn d _ (head_take i h)]
            rw [e] at h1
            linarith
          · rw [e] at h1
            obtain ⟨x, s', rfl⟩ := List.exists_cons_of_ne_nil h0
            have hx : x ≠ c := ha x (by simp)
            have hd : x ≠ d := h x (by simp)
            have : d = c := by
              revert hx hd; cases x <;> cases d <;> cases c <;> simp
            subst this
            refine ⟨0, by simp, ?_⟩
            rw [val_turn d _ h, mul_add, sgn_mul, h1]
            simp [val]

-- 盤：石の列を並べたもの
abbrev Board := List Row

def total (b : Board) : ℚ := (b.map val).sum

inductive Move (c : Bool) : Board → Board → Prop
  | here {s t : Row} {b : Board} :
      Take c s t → Move c (s :: b) (t :: b)
  | there {s : Row} {b b' : Board} :
      Move c b b' → Move c (s :: b) (s :: b')

-- c の人が、後手で必ず勝てる盤。
-- answer が必勝法：相手が b1 にしたら、answer b1 にして返す
inductive Second (c : Bool) : Board → Prop
  | mk {b : Board} (answer : Board → Board) :
      (∀ b1, Move (!c) b b1 → Move c b1 (answer b1)) →
      (∀ b1, Move (!c) b b1 → Second c (answer b1)) →
      Second c b

def stones (b : Board) : ℕ := (b.map List.length).sum

theorem move_lt {c : Bool} {b b' : Board} (h : Move c b b') :
    stones b' < stones b ∧
    sgn c * total b' < sgn c * total b := by
  induction h with
  | here h =>
    obtain ⟨i, hi, rfl⟩ := h
    have := loss c _ i hi
    have hl := (List.getElem?_eq_some_iff.mp hi).1
    simp only [stones, total, List.map_cons, List.sum_cons,
      List.length_take, mul_add]
    exact ⟨by omega, by linarith⟩
  | there _ ih =>
    simp only [stones, total, List.map_cons, List.sum_cons,
      mul_add] at ih ⊢
    exact ⟨by omega, by linarith [ih.2]⟩

-- 合計は、いちばん軽い石 1/2^k の倍数。
-- 合計が自分の側なら、ちょうど 1/2^k の損で済む手がある
theorem lightest (b : Board) : ∃ k : ℕ,
    (∃ z : ℤ, total b = z / 2 ^ k) ∧
    ∀ c, (0 < k ∨ 0 < sgn c * total b) → ∃ b', Move c b b' ∧
      sgn c * total b = sgn c * total b' + 1 / 2 ^ k := by
  induction b with
  | nil =>
    refine ⟨0, ⟨0, by simp [total]⟩, ?_⟩
    intro c h
    simp [total] at h
  | cons s b ih =>
    obtain ⟨k, ⟨z, hz⟩, hk⟩ := ih
    have ht : total (s :: b) = val s + total b := by
      simp [total]
    by_cases hs : s = []
    · subst hs
      have h0 : total ([] :: b) = total b := by simp [total, val]
      refine ⟨k, ⟨z, by rw [h0, hz]⟩, ?_⟩
      intro c h
      rw [h0] at h ⊢
      obtain ⟨b', hb, e⟩ := hk c h
      exact ⟨[] :: b', .there hb, by simpa [total, val] using e⟩
    · obtain ⟨j, ⟨y, hy⟩, hj⟩ := tip s hs
      have here : ∀ c, (0 < j ∨ 0 < sgn c * val s) →
          ∃ b', Move c (s :: b) b' ∧ sgn c * total (s :: b)
            = sgn c * total b' + 1 / 2 ^ j := by
        intro c h
        obtain ⟨i, hi, e⟩ := hj c h
        refine ⟨s.take i :: b, .here ⟨i, hi, rfl⟩, ?_⟩
        simp only [total, List.map_cons, List.sum_cons, mul_add]
        linarith
      have there : ∀ c, (0 < k ∨ 0 < sgn c * total b) →
          ∃ b', Move c (s :: b) b' ∧ sgn c * total (s :: b)
            = sgn c * total b' + 1 / 2 ^ k := by
        intro c h
        obtain ⟨b', hb, e⟩ := hk c h
        refine ⟨s :: b', .there hb, ?_⟩
        simp only [total, List.map_cons, List.sum_cons, mul_add] at e ⊢
        linarith
      rcases le_total k j with h | h
      · refine ⟨j, ⟨y + z * 2 ^ (j - k), ?_⟩, ?_⟩
        · rw [ht, hy, hz]
          have : (2 : ℚ) ^ j = 2 ^ k * 2 ^ (j - k) := by
            rw [← pow_add]; congr 1; omega
          push_cast
          rw [this]; field_simp
        · intro c hc
          by_cases h1 : 0 < j ∨ 0 < sgn c * val s
          · exact here c h1
          · push Not at h1
            obtain rfl : j = 0 := by omega
            obtain rfl : k = 0 := by omega
            apply there c
            right
            rw [ht, mul_add] at hc
            rcases hc with hc | hc
            · omega
            · linarith [h1.2]
      · refine ⟨k, ⟨y * 2 ^ (k - j) + z, ?_⟩, ?_⟩
        · rw [ht, hy, hz]
          have : (2 : ℚ) ^ k = 2 ^ j * 2 ^ (k - j) := by
            rw [← pow_add]; congr 1; omega
          push_cast
          rw [this]; field_simp
        · intro c hc
          by_cases h1 : 0 < k ∨ 0 < sgn c * total b
          · exact there c h1
          · push Not at h1
            obtain rfl : k = 0 := by omega
            obtain rfl : j = 0 := by omega
            apply here c
            right
            rw [ht, mul_add] at hc
            rcases hc with hc | hc
            · omega
            · linarith [h1.2]

-- 勝つ一手：合計が 0 より大きければ、0 以上にして渡せる
theorem good_move (c : Bool) (b : Board)
    (h : 0 < sgn c * total b) :
    ∃ b', Move c b b' ∧ 0 ≤ sgn c * total b' := by
  obtain ⟨k, ⟨z, hz⟩, hk⟩ := lightest b
  obtain ⟨b', hb, e⟩ := hk c (Or.inr h)
  refine ⟨b', hb, ?_⟩
  have hp : (0 : ℚ) < 2 ^ k := by positivity
  have h1 : (1 : ℚ) / 2 ^ k ≤ sgn c * total b := by
    rw [hz] at h ⊢
    rw [← mul_div_assoc] at h ⊢
    have h2 : 0 < sgn c * z := by
      by_contra h3
      push Not at h3
      exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h3 hp.le))
    have h4 : (1 : ℚ) ≤ sgn c * z := by
      cases c <;> simp only [sgn] at h2 ⊢ <;> norm_num at h2 ⊢
      · have : z < 0 := by exact_mod_cast h2
        have : z ≤ -1 := by omega
        have : (z : ℚ) ≤ -1 := by exact_mod_cast this
        linarith
      · have : 1 ≤ z := by exact_mod_cast h2
        exact_mod_cast this
    exact div_le_div_of_nonneg_right h4 hp.le
  linarith

-- 合計が 0 以上なら、黒さん（c = true）は後手で必ず勝てる。
-- 0 以下なら、白さん（c = false）が後手で必ず勝てる
theorem add_and_win (c : Bool) (b : Board)
    (h : 0 ≤ sgn c * total b) : Second c b := by
  induction hn : stones b using Nat.strong_induction_on
    generalizing b with
  | _ n ih =>
    have reply : ∀ b1, ∃ b2, Move (!c) b b1 →
        Move c b1 b2 ∧ 0 ≤ sgn c * total b2 := by
      intro b1
      by_cases h1 : Move (!c) b b1
      · have m1 := move_lt h1
        rw [sgn_not] at m1
        obtain ⟨b2, h2⟩ := good_move c b1 (by linarith [m1.2])
        exact ⟨b2, fun _ => h2⟩
      · exact ⟨b1, fun h2 => absurd h2 h1⟩
    choose answer ha using reply
    refine .mk answer (fun b1 h1 => (ha b1 h1).1) ?_
    intro b1 h1
    have m1 := move_lt h1
    have m2 := move_lt (ha b1 h1).1
    exact ih _ (by omega) (answer b1) (ha b1 h1).2 rfl

end Ishi
