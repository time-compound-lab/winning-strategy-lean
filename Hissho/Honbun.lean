import Mathlib

-- 本文に載せた短いコード（長いほうは GitHub のコード編 code-hen）

namespace Honbun1

example : 1 + 1 = 2 := by
  decide

-- 巣が二つ、鳩が三羽。同じ巣の二羽を見つける
example (f : ℕ → ℕ) (h : ∀ i < 3, f i < 2) :
    ∃ i j, i < j ∧ j < 3 ∧ f i = f j := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  by_cases e : f 0 = f 1
  · use 0, 1
    omega
  · by_cases e2 : f 1 = f 2
    · use 1, 2
      omega
    · use 0, 2
      omega

end Honbun1

namespace Honbun3

-- 隣のマスへ移ると、黒と白が入れ替わる
example (i j : ℕ) (h : (i + j) % 2 = 0) :
    (i + (j + 1)) % 2 = 1 := by
  omega

-- 黒と白が 1 マスずつ組になるなら、同じ数
example (black white pairs : ℕ)
    (h1 : black = pairs) (h2 : white = pairs)
    (h3 : black = 30) (h4 : white = 32) :
    False := by
  omega

-- 自分で書く：答え
example : ∃ i j : ℕ, (i = 0 ∨ i = 7) ∧
    (j = 0 ∨ j = 7) ∧ (i + j) % 2 = 1 := by
  use 0, 7
  decide

end Honbun3

namespace Honbun4

-- 一緒に裏返る二つを掛けると、変わらない
example (s c : ℤ) : (-1 * s) * (-1 * c) = s * c := by
  ring

-- 一手で変わらないなら、何手でも変わらない
theorem never_changes (value : ℕ → ℤ)
    (h : ∀ k, value (k + 1) = value k) (n : ℕ) :
    value n = value 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [h n, ih]

-- 自分で書く：答え
example (value : ℕ → ℤ)
    (h : ∀ k, value (k + 1) = value k)
    (h0 : value 0 = -1) : value 100 ≠ 1 := by
  rw [never_changes value h 100]
  omega

end Honbun4

namespace Honbun5

-- 一歩進んでも、合計は偶数のまま
example (a b c : ℕ) (h : (a + b) % 2 = 0) :
    (a + (b + c) + c) % 2 = 0 := by
  omega

-- 四つの陸は、出発点と終点の二つに収まらない
example : ¬ ∃ u v : Fin 4, ∀ x, x = u ∨ x = v := by
  decide

-- 自分で書く：答え
example : ∃ u v : Fin 2, ∀ x, x = u ∨ x = v := by
  use 0, 1
  decide

end Honbun5

namespace Honbun6

-- n 枚の引っ越しの手数
def steps : ℕ → ℕ
  | 0 => 0
  | n + 1 => steps n + 1 + steps n

#eval (List.range 8).map steps

theorem steps_eq (n : ℕ) : steps n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps, pow_succ]
    omega

-- 自分で書く：答え
example : ∃ n, 1000 < steps n := by
  use 10
  have h := steps_eq 10
  omega

end Honbun6

namespace Honbun7

-- Win n：石が n 個なら、手番の人が必ず勝てる
inductive Win : ℕ → Prop
  | mk {n : ℕ} (k : ℕ) :
      1 ≤ k ∧ k ≤ 3 ∧ k ≤ n →
      (∀ j, 1 ≤ j ∧ j ≤ 3 ∧ j ≤ n - k →
        Win (n - k - j)) →
      Win n

-- 石が 3 個なら、手番の人の勝ち
theorem win_three : Win 3 := by
  apply Win.mk 3
  · omega
  · intro j hj
    omega

-- 自分で書く：答え
theorem win_two : Win 2 := by
  apply Win.mk 2
  · omega
  · intro j hj
    omega

end Honbun7

namespace Honbun8

example : ¬ ∃ y : ℤ, ∀ x : ℤ, x < y := by
  intro h
  obtain ⟨y, hy⟩ := h
  have := hy y
  omega

end Honbun8

namespace Honbun9

-- 全部の山の排他的論理和
def nimSum : List ℕ → ℕ
  | [] => 0
  | a :: s => a ^^^ nimSum s

#eval nimSum [3, 5, 7]
#eval nimSum [2, 5, 7]

-- 自分で書く：答え
example :
    ∃ k, k < 7 ∧ nimSum [3, 5, k] = 0 := by
  use 6
  decide

end Honbun9

-- 付録B：ニムと対戦する
namespace Fuku9

-- 全部の山の排他的論理和
def nimSum : List ℕ → ℕ
  | [] => 0
  | a :: s => a ^^^ nimSum s

-- 全体を 0 にする手を探す
def best : ℕ → List ℕ → Option (List ℕ)
  | _, [] => none
  | x, a :: s =>
    if a ^^^ x < a then some ((a ^^^ x) :: s)
    else (best x s).map (a :: ·)

-- 勝てないときは、最初の山から 1 個だけ取る
def nudge : List ℕ → List ℕ
  | [] => []
  | 0 :: s => 0 :: nudge s
  | (a + 1) :: s => a :: s

def reply (s : List ℕ) : List ℕ :=
  (best (nimSum s) s).getD (nudge s)

#eval reply [1, 5, 7]

#eval reply [1, 3, 4]
#eval reply [1, 2, 2]
#eval reply [1, 0, 2]
#eval reply [1, 0, 0]
#eval reply [3, 5, 6]

end Fuku9

namespace Honbun10

-- 勝つ手があるか、どの手も勝てないか
example (good : ℕ → Prop) :
    (∃ c, good c) ∨ (∀ c, ¬ good c) := by
  by_cases h : ∃ c, good c
  · left
    exact h
  · right
    intro c hc
    exact h ⟨c, hc⟩

-- 自分で書く：答え
example (good : ℕ → Prop) (h : good 3) :
    ∃ c, good c := by
  use 3

end Honbun10

namespace Honbun11

-- 「変わる」：左だけ動けば、合わせた値は変わる
example (a a' b : ℕ) (h : a' ^^^ b = a ^^^ b) :
    a' = a := by
  have h2 : a' ^^^ b ^^^ b = a ^^^ b ^^^ b := by
    rw [h]
  simpa [Nat.xor_assoc] using h2

-- 佐伯のゲームの、六つの手のあとの値
#eval [1 ^^^ 3, 0 ^^^ 3, 3 ^^^ 3,
  2 ^^^ 2, 2 ^^^ 1, 2 ^^^ 0]

-- 自分で書く：答え
example : ∃ k, k < 5 ∧ (7 % 4) ^^^ k = 0 := by
  use 3
  decide

end Honbun11

namespace Honbun12

-- 盤：黒さんの行き先と、白さんの行き先
inductive Ban
  | mk (left right : List Ban)

-- 盤一つの行き先（true が黒さん、false が白さん）
def goes : Bool → Ban → List Ban
  | true, .mk l _ => l
  | false, .mk _ r => r

-- 盤一つの、いちばん長い手数（n 手まで数える）
def hands : ℕ → Ban → ℕ
  | 0, _ => 0
  | n + 1, .mk l r => (l ++ r).foldl
      (fun m x => max m (hands n x + 1)) 0

-- 並べた盤で、一手打った後の盤を全部
def after (me : Bool) : List Ban → List (List Ban)
  | [] => []
  | x :: s => (goes me x).map (· :: s) ++
      (after me s).map (x :: ·)

-- 次に打つ人 me が勝てるか（k 手までに終わる盤）
def wins : ℕ → Bool → List Ban → Bool
  | 0, _, _ => false
  | k + 1, me, s =>
    (after me s).any fun t => !wins k (!me) t

def judge (s : List Ban) : String :=
  if 20 < (s.map (hands 21)).sum then
    "20 手を超えるので、答えられません"
  else match wins 20 true s, wins 20 false s with
  | true, true => "先手の勝ち"
  | true, false => "いつも黒さんの勝ち"
  | false, true => "いつも白さんの勝ち"
  | false, false => "後手の勝ち"

-- 石の列を、端から一つずつ足して、盤にする
def ishi (s : String) : Ban :=
  s.toList.foldl (fun t c => match t, c with
    | .mk l r, '●' => .mk (t :: l) r
    | .mk l r, '○' => .mk l (t :: r)
    | .mk l r, _ => .mk (t :: l) (t :: r)) (.mk [] [])

def zero : Ban := ishi ""
def one : Ban := ishi "●"
def star : Ban := ishi "◎"
def half : Ban := ishi "●○"

#eval judge [half, half, ishi "○"]

-- 自分で書く：答え
#eval judge [half, half, half, ishi "○"]
#eval judge [half, star]
#eval judge [star, star]
#eval judge [half]
#eval judge [star]

-- 20 手を超えたら、間違えずに断る（2026-12-21 読者レビュー）
-- 石の列を使った残りの検算：石が 20 個を超えたら断る／15 章の一局
#eval judge [ishi "●○●", ishi "●○○", ishi "○"]
#eval judge [ishi "●●●●●●●●●●●", ishi "○○○○○○○○○○"]
#eval judge [(List.range 10).foldl (fun g _ => Ban.mk [g] []) zero,
  (List.range 9).foldl (fun g _ => Ban.mk [g] []) zero, ishi "○"]
#eval judge [(List.range 11).foldl (fun g _ => Ban.mk [g] []) zero,
  (List.range 9).foldl (fun g _ => Ban.mk [g] []) zero, ishi "○"]
#eval judge [(List.range 30).foldl (fun g _ => Ban.mk [g] []) zero]

-- 黒は足し、白は引く
def iro (c : Char) : ℚ := if c = '●' then 1 else -1

-- 重さ w から始めて、列を端から読む
def yomu : ℚ → List Char → ℚ
  | _, [] => 0
  | w, [c] => iro c * w
  | w, c :: d :: s =>
    let v := if w = 1 ∧ c = d then 1 else w / 2
    iro c * w + yomu v (d :: s)

def atai (s : String) : ℚ := yomu 1 s.toList

#eval atai "●○●"
#eval atai "●●○○○"

-- 足し算だけで言い当てる
def ateru (s : List String) : String :=
  let t := (s.map atai).sum
  if 0 < t then "いつも黒さんの勝ち"
  else if t < 0 then "いつも白さんの勝ち"
  else "後手の勝ち"

#eval ateru ["●○●", "●○", "○"]

-- 三個までの列を二つ。全部の組で、打った答えと合うか
def retsu : List String :=
  ["●", "●●", "●●●", "●○", "●●○", "●○●", "●○○",
   "○", "○○", "○○○", "○●", "○○●", "○●○", "○●●"]

#eval retsu.all fun a => retsu.all fun b =>
  ateru [a, b] == judge [ishi a, ishi b]

end Honbun12
