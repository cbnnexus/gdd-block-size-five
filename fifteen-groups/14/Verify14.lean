-- Lean 4.9.0, core distribution only
import Lean
namespace Design14
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

abbrev Perm := List Nat
abbrev Row := List Nat
def reps : List Perm := [
  [0, 1, 2, 3, 4],
  [0, 1, 3, 4, 2],
  [0, 1, 4, 2, 3],
  [0, 2, 1, 4, 3],
  [0, 2, 3, 1, 4],
  [0, 2, 4, 3, 1],
  [0, 3, 1, 2, 4],
  [0, 3, 2, 4, 1],
  [0, 3, 4, 1, 2],
  [0, 4, 1, 3, 2],
  [0, 4, 2, 1, 3],
  [0, 4, 3, 2, 1],
  [1, 2, 0, 3, 4],
  [1, 2, 3, 4, 0],
  [1, 2, 4, 0, 3],
  [1, 3, 0, 4, 2],
  [1, 3, 2, 0, 4],
  [1, 3, 4, 2, 0],
  [1, 4, 0, 2, 3],
  [1, 4, 2, 3, 0],
  [1, 4, 3, 0, 2],
  [2, 3, 0, 1, 4],
  [2, 3, 1, 4, 0],
  [2, 3, 4, 0, 1],
  [2, 4, 0, 3, 1],
  [2, 4, 1, 0, 3],
  [2, 4, 3, 1, 0],
  [3, 4, 0, 1, 2],
  [3, 4, 1, 2, 0],
  [3, 4, 2, 0, 1]]
def seeds : List Row := [
  [0, 56, 98, 182, 203],
  [0, 21, 105, 168, 196],
  [0, 35, 126, 154, 189],
  [0, 7, 16, 50, 120],
  [0, 8, 34, 46, 49],
  [0, 23, 96, 138, 206],
  [0, 29, 81, 89, 192],
  [0, 37, 103, 141, 200]]
def h : Perm := [1,0,3,2,4]
def pos [BEq α] (x : α) : List α → Nat
  | [] => 0
  | a::as => if x == a then 0 else pos x as + 1
def ins (n : Nat) : Row → Row
  | [] => [n]
  | a::as => if n <= a then n::a::as else a::ins n as
def k : Perm := [2,3,0,1,4]
def mul (p q : Perm) : Perm := q.map fun i => p.get! i
def inv (p : Perm) : Perm := (List.range 5).map fun i => pos i p
def canon (p : Perm) : Perm := if p.get! 0 < p.get! 1 then p else mul p h
def mate (i : Nat) := pos (canon (mul (reps.get! i) k)) reps
def move (a : Perm) (b x : Nat) :=
  7 * pos (canon (mul a (reps.get! (x / 7)))) reps + (x+b)%7

def evenPerm (p : Perm) : Bool :=
  p.length == 5 && p.all (· < 5) && p.eraseDups.length == 5 &&
  ((List.range 5).map fun i => ((p.drop (i+1)).filter (· < p.get! i)).length).foldl Nat.add 0 % 2 == 0

theorem representatives :
    (reps.length == 30 && reps.eraseDups.length == 30 &&
    reps.all (fun p => evenPerm p && canon p == p) && mate 0 == 21) = true := by decide

-- Distinct translates of one seed containing point zero.
def through (r : Row) : List Row :=
  (r.bind fun x =>
    let a := inv (reps.get! (x/7))
    [a, mul h a].map fun t =>
      (r.map (move t (7 - x%7))).foldr ins []).eraseDups

def star := seeds.bind through
def neighbors := star.bind fun r => r.drop 1
def wanted := (List.range 210).filter fun x => x/7 != 0 && x/7 != 21

theorem localCheck :
    ((seeds.map fun r => (through r).length) == [1,1,2,5,10,10,10,10] &&
    star.all (fun r => r.length == 5 && r.head! == 0 && r.all (· < 210)) &&
    neighbors.length == 196 &&
    (neighbors.map fun y => 2^y).foldl Nat.add 0 == (wanted.map fun y => 2^y).foldl Nat.add 0) = true := by decide

-- Expand independently of the test at zero and check every ordered pair.
def teamReps := (List.range 30).filter fun i => i < mate i
def label (x : Nat) : Nat :=
  let i := x/7
  let j := mate i
  pos (min i j) teamReps + 15 * (x%7 + if i < j then 0 else 7)

def orbit (r : Row) :=
  (reps.bind fun p => [p, mul p h].bind fun a =>
    (List.range 7).map fun b =>
      (r.map fun x => label (move a b x)).foldr ins []).eraseDups

def schedule := seeds.bind orbit
def valid (bs : List Row) : Bool := Id.run do
  if bs.length != 2058 then return false
  let mut seen := Array.mkArray 44100 false
  for row in bs do
    if row.length != 5 || row.eraseDups.length != 5 || !row.all (· < 210) then return false
    for x in row do
      for y in row do
        if x != y then
          let i := x*210+y
          if seen.get! i then return false
          seen := seen.set! i true
  for x in [:210] do
    for y in [:210] do
      if seen.get! (x*210+y) != (x%15 != y%15) then return false
  return true

theorem allPairs : valid schedule = true := by native_decide

#print axioms representatives
#print axioms localCheck
#print axioms allPairs
end Design14

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply a block list")
  let rows := Design14.schedule.toArray.qsort (fun a b => a.foldl (fun n x => 210*n+x) 0 < b.foldl (fun n x => 210*n+x) 0)
  let expected := String.join (rows.toList.map fun r => String.intercalate " " (r.map toString) ++ "\n")
  if expected.toUTF8.data != (← IO.FS.readBinFile path).data then
    throw (IO.userError "different bytes")
  IO.println "all bytes match"
