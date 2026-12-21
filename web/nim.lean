import Mathlib

-- 全部の山の排他的論理和
def nimSum : List ℕ → ℕ
  | [] => 0
  | a :: s => a ^^^ nimSum s

-- 全体を 0 にする手を探す
def best : ℕ → List ℕ → Option (List ℕ)
  | _, [] => none
  | x, a :: s =>
    if a ^^^ x < a then            -- ★ 減らせる山か
      some ((a ^^^ x) :: s)        -- ★ なら、その数に
    else (best x s).map (a :: ·)

-- 勝てないときは、最初の山から 1 個だけ取る
def nudge : List ℕ → List ℕ
  | [] => []
  | 0 :: s => 0 :: nudge s
  | (a + 1) :: s => a :: s

def reply (s : List ℕ) : List ℕ :=
  (best (nimSum s) s).getD (nudge s)

/- 遊び方：石の山は 3 個・5 個・7 個。先手は、あなたです。
   取った後の山を、すぐ下の [ ] に書くと、プログラムの手が返ってきます。
   返事は、画面の右（スマホでは下）の「All Messages」を押すと出ます。
   最後の 1 個を取った人の勝ち。 -/
#eval reply [1, 5, 7]
