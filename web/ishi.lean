import Mathlib

-- 盤：左さんの行き先と、右さんの行き先
inductive Ban
  | mk (left right : List Ban)

-- 盤一つの行き先（true が左さん、false が右さん）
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
  | true, false => "いつも左さんの勝ち"
  | false, true => "いつも右さんの勝ち"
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


-- 足し算だけで言い当てる
def ateru (s : List String) : String :=
  let t := (s.map atai).sum
  if 0 < t then "いつも左さんの勝ち"
  else if t < 0 then "いつも右さんの勝ち"
  else "後手の勝ち"


-- 三個までの列を二つ。全部の組で、打った答えと合うか
def retsu : List String :=
  ["●", "●●", "●●●", "●○", "●●○", "●○●", "●○○",
   "○", "○○", "○○○", "○●", "○○●", "○●○", "○●●"]

/- 使い方：すぐ下の [ ] に、並べたい石の列を書くと、誰が勝つかが返ってきます。
   返事は、画面の右（スマホでは下）の「All Messages」を押すと出ます。
   ishi の後の " " に、机の端から順に、● と ○ を並べます。硬貨は ◎。 -/
#eval judge [ishi "●○", ishi "●○", ishi "○"]
