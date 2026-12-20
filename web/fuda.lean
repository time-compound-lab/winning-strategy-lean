import Mathlib

-- 札：左さんの行き先と、右さんの行き先
inductive Fuda
  | mk (left right : List Fuda)

-- 札一枚の行き先（true が左さん、false が右さん）
def goes : Bool → Fuda → List Fuda
  | true, .mk l _ => l
  | false, .mk _ r => r

-- 並べた盤で、一手打った後の盤を全部
def after (me : Bool) : List Fuda → List (List Fuda)
  | [] => []
  | x :: s => (goes me x).map (· :: s) ++
      (after me s).map (x :: ·)

-- 次に打つ人 me が勝てるか（k 手までに終わる盤）
def wins : ℕ → Bool → List Fuda → Bool
  | 0, _, _ => false
  | k + 1, me, s =>
    (after me s).any fun t => !wins k (!me) t

def judge (s : List Fuda) : String :=
  match wins 20 true s, wins 20 false s with
  | true, true => "先手の勝ち"
  | true, false => "いつも左さんの勝ち"
  | false, true => "いつも右さんの勝ち"
  | false, false => "後手の勝ち"

def zero : Fuda := .mk [] []
def one : Fuda := .mk [zero] []
def minusOne : Fuda := .mk [] [zero]
def star : Fuda := .mk [zero] [zero]
def half : Fuda := .mk [zero] [one]

#eval judge [half, half, minusOne]

-- 席を替える
def swap : Fuda → Fuda
  | .mk l r => .mk (r.map swap) (l.map swap)

-- x が y 以下か：差を打ち、先に打つ右さんが勝てない
def leq (x y : Fuda) : Bool :=
  !wins 20 false [y, swap x]

#eval leq half one
#eval leq one half

def quarter : Fuda := .mk [zero] [half]
def threeQ : Fuda := .mk [half] [one]
def two : Fuda := .mk [one] []

def numbers : List Fuda :=
  [zero, quarter, half, threeQ, one, two]

-- どの二つも、比べられるか
def lined (s : List Fuda) : Bool :=
  s.all fun x => s.all fun y => leq x y || leq y x

#eval lined numbers
#eval lined (star :: numbers)

-- 先生の三枚の札
#eval judge [threeQ, half, swap one]

-- 左さんの一手ごとに、勝てるか
#eval (after true [threeQ, half, swap one]).map
  fun t => !wins 20 false t

/- 使い方：すぐ下の [ ] に、並べたい札を書くと、誰が勝つかが、画面の返事の欄に出ます。
   札の名前：zero one two half quarter threeQ star。席を替えた札は swap half のように。 -/
#eval judge [half, half, swap one]
