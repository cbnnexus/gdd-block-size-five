-- Lean 4.9.0, no external packages
import Lean
namespace Teams58
abbrev Blocks := List (List Nat)
def dm : Blocks := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 2, 5, 7, 9, 12, 4, 1, 14, 11, 3, 6, 8, 10, 13], [0, 6, 3, 14, 10, 7, 13, 4, 11, 2, 8, 5, 1, 12, 9], [0, 10, 6, 1, 11, 2, 7, 12, 3, 8, 13, 4, 14, 9, 5]]
-- Directed difference tests. An n-bit total with n ones from n
-- powers of two means there was no carry, hence no repeated exponent.
def complete (n : Nat) (ks : List Nat) : Bool :=
  ks.length == n && ks.all (· < n) &&
  ks.foldl (fun a k => a + 2^k) 0 == 2^n-1

def keys (bs : Blocks) (f : Nat → Nat → Nat) :=
  bs.bind fun b => b.bind fun x => (b.filter (· != x)).map (f x)

set_option maxRecDepth 65000
set_option maxHeartbeats 4000000

def test15 : Bool :=
  dm.all (fun r => r.length == 15 && r.head! == 0) &&
  (List.range 5).all fun i => (List.range i).all fun j =>
    complete 15 ((List.range 15).map fun k =>
      (15+(dm.get! i).get! k-(dm.get! j).get! k)%15)

theorem matrix : test15 = true := by decide

def grid5 : Blocks :=
  (List.range 14).bind fun c => (List.range 15).map fun j =>
    dm.enum.map fun r => 15*r.1+(r.2.get! (c+1)+j)%15

def holePair (a b : Nat) :=
  if a == 14 then 28+b/7
  else if b == 14 then 26+a/7
  else if a/7 == b/7 then (7+b%7-a%7)%7-1+6*(a/7)
  else 12+7*(a/7)+(7+b%7-a%7)%7


def seven : Blocks := [[0,20,37,78,100], [0,16,41,69,89], [0,17,53,71,81],
    [0,18,72,80,96], [0,28,35,49,104], [0,23,43,85,99], [0,27,40,74,94]]
def nine : Blocks := [[0,16,48,43,131], [0,17,108,104,55], [0,18,70,76,99],
    [0,22,42,106,63], [0,28,37,69,102], [0,41,98,87,119]]

def turn (i a : Nat) := if a < 3 then (a+i)%3 else a
def key7 (x y : Nat) :=
  let d := (7+y/15-x/15)%7
  let i := if d == 1 || d == 3 then 0 else if d == 4 || d == 5 then 1 else 2
  let a := 3 * turn i (x%15/3)
  let b := 3 * turn i (y%15/3) + (3+y%3-x%3)%3
  if d == 0 || a == b then 140
  else (if d*2^i%7 == 1 then 0 else 70)+14*(a/3)+(if b < a then b else b-1)

def key9 (x y : Nat) :=
  let d := (9+y/15-x/15)%9
  if d == 0 || x%15 == y%15 then 120
  else 30*(min d (9-d)-1)+holePair (x%15) (y%15)

theorem gridKeys : complete 140 (keys seven key7) = true ∧
    complete 120 (keys nine key9) = true := by decide

def grid7 : Blocks :=
  seven.bind fun b => (List.range 3).bind fun i =>
  (List.range 7).bind fun s => (List.range 3).map fun t =>
    b.map fun x => 15*((2^i*(x/15)+s)%7)+3*turn i (x%15/3)+(x+t)%3

def grid9 : Blocks :=
  nine.bind fun b => [1,8].bind fun a =>
  (List.range 9).bind fun s => (List.range 7).map fun t =>
    b.map fun x =>
      let y := x%15
      15*((a*(x/15)+s)%9)+(if y == 14 then 14 else 7*(y/7)+(y+t)%7)

def six : Blocks := [[80,41,45,18,25],[0,1,41,67,88],[0,21,29,63,73],[0,14,39,40,71],
    [0,5,34,81,83],[0,4,13,16,84],[0,8,32,52,85],[0,11,17,42,79]]
def eight : Blocks := [[0,4,9,10,12],[0,20,37,52,88],[0,29,48,55,78],[0,22,40,65,81]]
def fours : Blocks := [[0,13,46,67],[0,11,38,73]]

def key6 (x y : Nat) :=
  let d := (90+y-x)%90
  if d%15 == 0 || d%18 == 0 then 160 else 80*(x%2)+d-1-d/15-d/18
def key8 (x y : Nat) :=
  let d := (112+y-x)%112
  if d%14 == 0 then 104 else d-1-d/14
theorem fillKeys : complete 160 (keys six key6) = true ∧
    complete 104 (keys (eight ++ fours) key8) = true ∧
    (fours.all fun b => complete 4 (b.map (·%4))) = true := by decide

def fill6 : Blocks :=
  (six.bind fun b => (List.range 45).map fun i => b.map fun x => (x+2*i)%90) ++
  (List.range 18).map fun j => (List.range 5).map fun i => 18*i+j

def fill8 : Blocks :=
  (List.range 112).bind fun t =>
    let label := fun (x : Nat) => let y := (x+t)%112; 15*(y/14)+y%14
    (eight.map fun b => b.map label) ++
    (fours.enum.map fun z => (15*(4*z.1+t%4)+14)::z.2.map label)

def mul (x y : Nat) :=
  let next := fun (z : Nat) => if z < 4 then 2*z else 2*z ^^^ 11
  (if y%2 == 1 then x else 0) ^^^ (if y/2%2 == 1 then next x else 0) ^^^
    (if y/4 == 1 then next (next x) else 0)

def coords : List (Nat × Nat) :=
  (List.range 9).bind fun x => ((List.range 8).filter fun y =>
    x == 0 || x == 8 || (y != mul x x && y != mul 2 (mul x x))).map fun y => (x,y)
def pick (f : Nat → Nat → Bool) :=
  ((coords.enum.filter fun p => f p.2.1 p.2.2).map Prod.fst)
def groups := (List.range 9).map fun i => pick fun x _ => x == i
def lines := (List.range 8).bind fun m => (List.range 8).map fun t =>
  pick fun x y => if x == 8 then y == m else y == (mul m x ^^^ t)
def rowKey (x y : Nat) := 57*x+(if y < x then y else y-1)

theorem master : coords.length = 58 ∧
    (groups.all fun b => b.length == 6 || b.length == 8) = true ∧
    (lines.all fun b => b.length == 5 || b.length == 7 || b.length == 9) = true ∧
    complete 3306 (keys (groups ++ lines) rowKey) = true := by decide

def lift (ps : List Nat) (bs : Blocks) : Blocks :=
  bs.map fun b => b.map fun x => 15*(ps.get! (x/15))+x%15

def schedule : Blocks :=
  (groups ++ lines).bind fun b => lift b (match b.length with
    | 5 => grid5
    | 6 => fill6
    | 7 => grid7
    | 8 => fill8
    | _ => grid9)

def valid (bs : Blocks) : Bool := Id.run do
  if bs.length != 35322 then return false
  let mut count := Array.mkArray (870*870) 0
  for row in bs do
    if row.length != 5 || row.eraseDups.length != 5 || !row.all (· < 870) then return false
    for x in row do
      for y in row do
        if x != y then
          let k := 870*x+y
          count := count.set! k (count.get! k + 1)
  for x in [:870] do
    for y in [:870] do
      if count.get! (870*x+y) != (if x%15 == y%15 then 0 else 1) then return false
  return true

theorem allPairs : valid schedule = true := by native_decide
#print axioms fillKeys
#print axioms master
#print axioms matrix
#print axioms gridKeys
#print axioms allPairs
end Teams58

def main (args : List String) : IO Unit := do
  if let [file] := args then
    let data ← IO.FS.readFile file
    let lines := Teams58.schedule.map fun b => String.intercalate " " (((b.toArray.qsort (· < ·)).toList.map toString))
    if lines.toArray.qsort (· < ·) != ((data.splitOn "\n").dropLast).toArray.qsort (· < ·) || !data.endsWith "\n" then
      throw (IO.userError "block list mismatch")
    IO.println "all rows match"
