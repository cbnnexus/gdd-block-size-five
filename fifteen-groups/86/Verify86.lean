-- Lean 4.9.0, no external packages
import Lean
namespace Teams86

abbrev Blocks := List (List Nat)

-- Directed difference test. An n-bit sum equal to 2^n - 1 from n powers of two
-- with exponents < n implies no carries, hence every exponent 0 .. n-1 occurs once.
def complete (n : Nat) (ks : List Nat) : Bool :=
  ks.length == n && ks.all (· < n) &&
  ks.foldl (fun a k => a + 2^k) 0 == 2^n - 1

def keys (bs : Blocks) (f : Nat → Nat → Nat) : List Nat :=
  bs.bind fun b => b.bind fun x => (b.filter (· != x)).map (f x)

set_option maxRecDepth 65000
set_option maxHeartbeats 4000000

-- 1. All 15 projections of TD(6,8). Keep only 0,1,2 in its last group.
def twice (x : Nat) : Nat := if x < 4 then 2*x else (2*x) ^^^ 11

def td68 : Blocks :=
  (List.range 8).bind fun a => (List.range 8).map fun b =>
    [a, a ^^^ b, a ^^^ twice b, a ^^^ b ^^^ twice b, a ^^^ twice (twice b), b]

def testTD68 : Bool :=
  td68.all (fun row => row.length == 6 && row.all (· < 8)) &&
  (List.range 6).all fun i => (List.range i).all fun j =>
    complete 64 (td68.map fun row => 8 * row.get! i + row.get! j)

theorem master86 : testTD68 = true := by decide

def lines86 : Blocks :=
  td68.map fun row => (row.enum.filter fun (i,x) => i < 5 || x < 3).map fun (i,x) => 8*i+x

-- 2. Local grids. The label is 30*row + 15*bit + column.
def long5 : Blocks := [
  [0,35,67,107,148], [0,37,62,114,145], [0,47,79,106,143],
  [0,54,73,115,149], [0,56,85,97,141]]

def long6 : Blocks := [
  [10,37,71,108,120], [3,31,72,111,150], [2,53,73,97,150],
  [22,41,84,94,150], [10,57,79,95,150], [6,59,76,107,150],
  [25,39,68,116,150], [20,58,78,104,150]]

def slopes (k : Nat) := if k == 5 then [6,9,12] else [3,6]
def starters (k : Nat) := if k == 5 then long5 else long6
def mult (k b : Nat) := if k == 5 && b == 1 then 4 else 1

-- Orient ordinary rows at distance 1 or 2 forward. From row 5 point to ordinary rows.
def key (k x y : Nat) : List Nat :=
  let i := x/30
  let j := y/30
  let d := (5+j-i)%5
  let t := if i == 5 then 2 else d-1
  let delta := (mult k (x/15%2) * (15 + y%15 - x%15))%15
  if i == j || delta == 0 then [999]
  else if i == 5 || (j < 5 && (d == 1 || d == 2)) then
    [28*t + 14*((x/15+y/15)%2) + delta - 1]
  else []

def testGrid (k : Nat) : Bool :=
  let ks := (starters k).bind fun b =>
    b.bind fun x => (b.filter (· != x)).bind (key k x)
  (starters k).all (fun b => b.length == 5 && b.eraseDups.length == 5 && b.all (· < k*30)) &&
  complete (28*(k-3)) (ks ++ (slopes k).bind fun s => [s-1, 28 + 2*s%15 - 1])

theorem gridFive : testGrid 5 = true := by decide
theorem gridSix : testGrid 6 = true := by decide

def develop (k n : Nat) (row : List Nat) : Blocks :=
  (List.range n).bind fun r =>
    (List.range 2).bind fun b => (List.range 15).map fun a =>
      row.map fun x =>
        let i := if x/30 == 5 then 5 else (x/30+r)%5
        30*i + 15*((x/15+b)%2) + (mult k b * x + a)%15

def grid (k : Nat) : Blocks :=
  ((slopes k).bind fun t => develop k 1 ((List.range 5).map fun i => 30*i+i*t%15)) ++
  ((starters k).bind (develop k 5))

-- 3. 5-GDD of type 6^15 (Forbes 2023, Theorem 2.1)
def six : Blocks := [
  [80, 41, 45, 18, 25], [0, 1, 41, 67, 88], [0, 21, 29, 63, 73], [0, 14, 39, 40, 71],
  [0, 5, 34, 81, 83], [0, 4, 13, 16, 84], [0, 8, 32, 52, 85], [0, 11, 17, 42, 79]
]

def key6 (x y : Nat) : Nat :=
  let d := (90 + y - x) % 90
  if d % 15 == 0 || d % 18 == 0 then 160 else 80 * (x % 2) + d - 1 - d / 15 - d / 18

theorem fill6Keys : complete 160 (keys six key6) = true := by decide

def fill6 : Blocks :=
  (six.bind fun b => (List.range 45).map fun i => b.map fun x => (x + 2 * i) % 90) ++
  (List.range 18).map fun j => (List.range 5).map fun i => 18 * i + j

-- 4. 5-GDD of type 16^15 via (61,5,1) difference family (4^15) inflated by TD(5,4) over GF(4)
def df61 : Blocks := [[0, 1, 15, 43, 50], [0, 2, 40, 10, 34], [0, 3, 16, 25, 20]]

def key61 (x y : Nat) : Nat :=
  let d := (61 + y - x) % 61
  if d == 0 then 60 else d - 1

theorem fill4Keys : complete 60 (keys df61 key61) = true := by decide

def gf4Mul (a b : Nat) : Nat :=
  match a, b with
  | 0, _ | _, 0 => 0
  | 1, x | x, 1 => x
  | 2, 2 => 3
  | 2, 3 | 3, 2 => 1
  | _, _ => 2

def td54 : Blocks :=
  (List.range 4).bind fun a => (List.range 4).map fun b =>
    [a, b, a ^^^ b, a ^^^ gf4Mul 2 b, a ^^^ gf4Mul 3 b]

def testTD54 : Bool :=
  (List.range 5).all fun i => (List.range i).all fun j =>
    complete 16 (td54.map fun row => 4 * row.get! i + row.get! j)

theorem td54Check : testTD54 = true := by decide

-- Build fill4 (168 blocks on 0..59 with teams x mod 15) and inflate to fill16 (2,688 blocks on 0..239)
def sortNat (xs : List Nat) : List Nat := (xs.toArray.qsort (· < ·)).toList

def bibd61 : Blocks :=
  df61.bind fun b => (List.range 61).map fun t => sortNat (b.map fun x => (x + t) % 61)

def groups61 : Blocks :=
  let raw := (bibd61.filter fun b => b.contains 0).map fun b => b.filter (· != 0)
  (raw.toArray.qsort fun a b => a.head! < b.head!).toList

def relabel61 (p : Nat) : Nat :=
  match groups61.enum.find? fun g => g.2.contains p with
  | some (team, grp) =>
    match grp.enum.find? fun r => r.2 == p with
    | some (row, _) => 15 * row + team
    | none => 0
  | none => 0

def fill4 : Blocks :=
  (bibd61.filter fun b => !b.contains 0).map fun b => b.map relabel61

def fill16 : Blocks :=
  fill4.bind fun blk => td54.map fun t =>
    (blk.zip t).map fun (x, c) => 15 * (4 * (x / 15) + c) + x % 15

-- Assemble the design.
def groups86 : Blocks :=
  (List.range 5).map (fun x => (List.range 8).map fun j => 8*x+j) ++ [[40,41,42]]

def lift (ps : List Nat) (bs : Blocks) : Blocks :=
  bs.map fun b => b.map fun x => 30 * (ps.get! (x / 30)) + x % 30

def schedule : Blocks :=
  (groups86.bind fun g => lift g (if g.length == 3 then fill6 else fill16)) ++
  (lines86.bind fun ln => lift ln (grid ln.length))

def valid (bs : Blocks) : Bool := Id.run do
  if bs.length != 77658 then return false
  let mut count := Array.mkArray (1290 * 1290) (0 : UInt8)
  for row in bs do
    if row.length != 5 || row.eraseDups.length != 5 || !row.all (· < 1290) then return false
    for x in row do
      for y in row do
        if x != y then
          let k := 1290 * x + y
          if count.get! k != 0 then return false
          count := count.set! k 1
  for x in [:1290] do
    for y in [:1290] do
      let want : UInt8 := if x % 15 == y % 15 then 0 else 1
      if count.get! (1290 * x + y) != want then return false
  return true

theorem allPairs : valid schedule = true := by native_decide

#print axioms master86
#print axioms gridFive
#print axioms gridSix
#print axioms fill6Keys
#print axioms fill4Keys
#print axioms td54Check
#print axioms allPairs

end Teams86

def main (args : List String) : IO Unit := do
  if let [file] := args then
    let data ← IO.FS.readFile file
    let lines := Teams86.schedule.map fun b =>
      String.intercalate " " ((b.toArray.qsort (· < ·)).toList.map toString)
    if lines.toArray.qsort (· < ·) != ((data.splitOn "\n").dropLast).toArray.qsort (· < ·) || !data.endsWith "\n" then
      throw (IO.userError "block list mismatch")
    IO.println "all rows match"


