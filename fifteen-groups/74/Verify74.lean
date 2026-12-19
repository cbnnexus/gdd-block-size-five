-- Lean 4.9.0, no external packages
import Lean
namespace Teams74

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

-- 1. PBD(75,{5,7}) on three layers, then delete 74.
def seed : Blocks := [
  [0,25,50,51,53,57,67],
  [7,20,26,50,55],
  [17,27,32,50,62],
  [1,21,30,42,50],
  [6,9,13,23,50],
  [4,10,36,37,50],
  [3,19,39,41,50],
  [31,34,38,48,50],
  [11,12,29,35,50],
  [14,16,28,44,50]
]

-- First layer, second layer, directed difference modulo 25.
-- For equal layers omit zero, giving 3*24 + 6*25 keys.
def key75 (x y : Nat) : Nat :=
  let a := x / 25
  let b := y / 25
  let d := (25 + y % 25 - x % 25) % 25
  if a == b then
    if d == 0 then 222 else 24*a+d-1
  else 72 + 25 * (2*a + (if b < a then b else b-1)) + d

def cert75 : Bool :=
  seed.map List.length == [7,5,5,5,5,5,5,5,5,5] &&
  seed.all (fun b => b.all (· < 75)) &&
  complete 222 (keys seed key75)

theorem master75 : cert75 = true := by decide

def sortNat (xs : List Nat) : List Nat := (xs.toArray.qsort (· < ·)).toList

def pbd : Blocks :=
  seed.bind fun b => (List.range 25).map fun s =>
    sortNat (b.map fun x => 25 * (x / 25) + (x+s) % 25)

def groups74 : Blocks :=
  (pbd.filter (·.contains 74)).map fun b => b.filter (· != 74)
def lines74 : Blocks := pbd.filter fun b => !b.contains 74

-- 2. 5-MGDD of type 15^5 (difference matrix over Z_15)
def dm : Blocks := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 2, 5, 7, 9, 12, 4, 1, 14, 11, 3, 6, 8, 10, 13],
  [0, 6, 3, 14, 10, 7, 13, 4, 11, 2, 8, 5, 1, 12, 9],
  [0, 10, 6, 1, 11, 2, 7, 12, 3, 8, 13, 4, 14, 9, 5]
]

def test15 : Bool :=
  dm.all (fun r => r.length == 15 && r.head! == 0) &&
  (List.range 5).all fun i => (List.range i).all fun j =>
    complete 15 ((List.range 15).map fun k =>
      (15 + (dm.get! i).get! k - (dm.get! j).get! k) % 15)

theorem matrix : test15 = true := by decide

def grid5 : Blocks :=
  (List.range 14).bind fun c => (List.range 15).map fun j =>
    dm.enum.map fun r => 15 * r.1 + (r.2.get! (c + 1) + j) % 15

-- 3. 5-MGDD of type 15^7 (7 starters under order-63 action)
def seven : Blocks := [
  [0, 20, 37, 78, 100], [0, 16, 41, 69, 89], [0, 17, 53, 71, 81],
  [0, 18, 72, 80, 96], [0, 28, 35, 49, 104], [0, 23, 43, 85, 99],
  [0, 27, 40, 74, 94]
]

def turn (i a : Nat) : Nat := if a < 3 then (a + i) % 3 else a

def key7 (x y : Nat) : Nat :=
  let d := (7 + y / 15 - x / 15) % 7
  let i := if d == 1 || d == 3 then 0 else if d == 4 || d == 5 then 1 else 2
  let a := 3 * turn i (x % 15 / 3)
  let b := 3 * turn i (y % 15 / 3) + (3 + y % 3 - x % 3) % 3
  if d == 0 || a == b then 140
  else (if d * 2 ^ i % 7 == 1 then 0 else 70) + 14 * (a / 3) + (if b < a then b else b - 1)

theorem grid7Keys : complete 140 (keys seven key7) = true := by decide

def grid7 : Blocks :=
  seven.bind fun b => (List.range 3).bind fun i =>
  (List.range 7).bind fun s => (List.range 3).map fun t =>
    b.map fun x => 15 * ((2 ^ i * (x / 15) + s) % 7) + 3 * turn i (x % 15 / 3) + (x + t) % 3

-- 4. 5-GDD of type 6^15 (Forbes 2023, Theorem 2.1)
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

-- 5. A 5-GDD of type 4^15 from a difference family modulo 61
def df61 : Blocks := [[0, 1, 15, 43, 50], [0, 2, 40, 10, 34], [0, 3, 16, 25, 20]]

def key61 (x y : Nat) : Nat :=
  let d := (61 + y - x) % 61
  if d == 0 then 60 else d - 1

theorem fill4Keys : complete 60 (keys df61 key61) = true := by decide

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

-- 6. Assembly and direct pair test
def lift (ps : List Nat) (bs : Blocks) : Blocks :=
  bs.map fun b => b.map fun x => 15 * (ps.get! (x / 15)) + x % 15

def schedule : Blocks :=
  (groups74.bind fun g => lift g (if g.length == 6 then fill6 else fill4)) ++
  (lines74.bind fun ln => lift ln (if ln.length == 5 then grid5 else grid7))

def valid (bs : Blocks) : Bool := Id.run do
  if bs.length != 57498 then return false
  let mut count := Array.mkArray (1110 * 1110) (0 : UInt8)
  for row in bs do
    if row.length != 5 || row.eraseDups.length != 5 || !row.all (· < 1110) then return false
    for x in row do
      for y in row do
        if x != y then
          let k := 1110 * x + y
          if count.get! k != 0 then return false
          count := count.set! k 1
  for x in [:1110] do
    for y in [:1110] do
      let want : UInt8 := if x % 15 == y % 15 then 0 else 1
      if count.get! (1110 * x + y) != want then return false
  return true

theorem allPairs : valid schedule = true := by native_decide

#print axioms master75
#print axioms matrix
#print axioms grid7Keys
#print axioms fill6Keys
#print axioms fill4Keys
#print axioms allPairs

end Teams74

def main (args : List String) : IO Unit := do
  if let [file] := args then
    let data ← IO.FS.readFile file
    let lines := Teams74.schedule.map fun b =>
      String.intercalate " " ((b.toArray.qsort (· < ·)).toList.map toString)
    if lines.toArray.qsort (· < ·) != ((data.splitOn "\n").dropLast).toArray.qsort (· < ·) || !data.endsWith "\n" then
      throw (IO.userError "block list mismatch")
    IO.println "all rows match"
