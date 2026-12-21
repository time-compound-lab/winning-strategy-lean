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


-- 石を全部裏返す（席を替える）
def swap : Ban → Ban
  | .mk l r => .mk (r.map swap) (l.map swap)

-- x が y 以下か：差を打ち、先に打つ右さんが勝てない
def leq (x y : Ban) : Bool :=
  !wins 20 false [y, swap x]


def quarter : Ban := ishi "●○○"
def threeQ : Ban := ishi "●○●"
def two : Ban := ishi "●●"

def numbers : List Ban :=
  [zero, quarter, half, threeQ, one, two]

-- どの二つも、比べられるか
def lined (s : List Ban) : Bool :=
  s.all fun x => s.all fun y => leq x y || leq y x

/- 使い方：すぐ下の [ ] に、並べたい石の列を書くと、誰が勝つかが返ってきます。
   返事は、画面の右（スマホでは下）の「All Messages」を押すと出ます。
   ishi の後の " " に、机の端から順に、● と ○ を並べます。硬貨は ◎。 -/
#eval judge [ishi "●○", ishi "●○", ishi "○"]
