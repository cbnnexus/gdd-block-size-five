import Lean

/- Lean 4.9.0. Executable verification of the Bluskov packing, and
   arithmetic lemmas only. The upper-bound search is external. -/

def blocks : List (List Nat) :=
 [[0,1,2,24,26],
  [0,3,5,15,28],
  [0,4,18,22,25],
  [0,6,9,12,23],
  [0,7,17,20,27],
  [0,8,10,11,29],
  [0,13,14,16,21],
  [1,3,6,20,21],
  [1,4,7,8,12],
  [1,5,16,22,29],
  [1,9,10,25,28],
  [1,11,14,18,27],
  [1,13,17,19,23],
  [2,3,11,12,19],
  [2,4,14,20,28],
  [2,5,9,13,18],
  [2,6,7,25,29],
  [2,8,15,16,17],
  [2,10,21,22,27],
  [3,4,9,16,27],
  [3,7,13,22,26],
  [3,8,14,23,25],
  [3,10,17,18,24],
  [4,5,11,23,26],
  [4,6,10,13,15],
  [4,19,21,24,29],
  [5,6,8,24,27],
  [5,7,10,14,19],
  [5,12,17,21,25],
  [6,11,17,22,28],
  [7,9,11,15,21],
  [7,16,23,24,28],
  [8,9,19,20,22],
  [8,18,21,26,28],
  [9,14,17,26,29],
  [10,12,16,20,26],
  [11,13,20,24,25],
  [12,13,27,28,29],
  [12,14,15,22,24],
  [15,18,20,23,29],
  [15,19,25,26,27]]

def validBlock (b : List Nat) : Bool :=
  b.length == 5 && b.all (fun x => x < 30) && b.eraseDups.length == 5

def packed : List (List Nat) -> Bool
  | [] => true
  | b :: bs => validBlock b &&
      bs.all (fun c => (b.filter (fun x => c.contains x)).length <= 1) &&
      packed bs

theorem lower : blocks.length = 41 ∧ packed blocks = true := by
  native_decide

theorem degreeBound (r : Nat) (h : 4*r ≤ 29) : r ≤ 7 := by omega
theorem packingBound (b : Nat) (h : 5*b ≤ 30*7) : b ≤ 42 := by omega
theorem relationCount (r : Nat) (sylvester : 2*r ≤ 42 + 17) :
    r + 2 ≤ 31 := by omega

-- Integer lifts of sum(v), c, v_i, v_mate(i)
theorem paired (s c x y : Int)
    (total : (7*s - 42*c) % 5 = 0)
    (row1 : (6*x + s - y - 7*c) % 5 = 0)
    (row2 : (6*y + s - x - 7*c) % 5 = 0) :
    c % 5 = 0 ∧ s % 5 = 0 ∧ (x-y) % 5 = 0 := by omega

theorem squareSum (q t : Int) (h : (10*q + 100*t) % 25 = 0) :
    q % 5 = 0 := by omega
