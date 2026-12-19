-- Lean 4.9.0, no external packages
import Lean
namespace Teams82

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

-- 1. 82-row master: {5,7}-GDD of type 6^11 16^1
def rho6 (l : Nat) : Nat :=
  match l with
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 1

def mOrd (p : Nat) : Nat := 11 * rho6 (p / 11) + (3 * (p % 11)) % 11

def shiftOrd (s p : Nat) : Nat := 11 * (p / 11) + (p % 11 + s) % 11

def b5Seed : List Nat := [0, 12, 25, 42, 49, 59]
def aSeeds : Blocks := [[1, 7, 22, 31], [13, 23, 29, 20], [16, 41, 39, 21]]
def bFixed : Blocks := [
  [0, 13, 28, 40, 54, 63],
  [0, 14, 31, 38, 48, 56],
  [0, 15, 23, 36, 53, 60],
  [0, 17, 29, 43, 52, 57],
  [0, 20, 27, 37, 45, 58]
]

def iterM : Nat → List Nat → List Nat
  | 0, b => b
  | n + 1, b => iterM n (b.map mOrd)

def aAll : Blocks := aSeeds.bind fun b => (List.range 5).map fun k => iterM k b

def key82 (x y : Nat) : Nat :=
  let d := (11 + y % 11 - x % 11) % 11
  if d == 0 then 360 else 10 * (6 * (x / 11) + y / 11) + (d - 1)

def masterTest : Bool :=
  complete 66 (b5Seed ++ aAll.join) &&
  (bFixed ++ [b5Seed]).all (fun b => complete 6 (b.map (· / 11))) &&
  complete 360 (keys (bFixed ++ [b5Seed] ++ aAll) key82)

theorem master82 : masterTest = true := by decide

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

-- 5. 5-GDD of type 16^15 via (61,5,1) difference family (4^15) inflated by TD(5,4) over GF(4)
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

-- 6. Assemble full 82^15 schedule (70,602 blocks on 1,230 points)
def groups82 : Blocks :=
  (List.range 11).map (fun x => (List.range 6).map fun l => 11 * l + x) ++
  [(List.range 16).map (· + 66)]

def lines82 : Blocks :=
  (bFixed.enum.bind fun (k, blk) =>
    (List.range 11).map fun s => sortNat ((blk.map (shiftOrd s)) ++ [66 + k])) ++
  ((List.range 11).bind fun s =>
    [sortNat ((b5Seed.map (shiftOrd s)) ++ [71 + s])] ++
    aAll.map fun blk => sortNat ((blk.map (shiftOrd s)) ++ [71 + s]))

def lift (ps : List Nat) (bs : Blocks) : Blocks :=
  bs.map fun b => b.map fun x => 15 * (ps.get! (x / 15)) + x % 15

def schedule : Blocks :=
  (groups82.bind fun g => lift g (if g.length == 6 then fill6 else fill16)) ++
  (lines82.bind fun ln => lift ln (if ln.length == 5 then grid5 else grid7))

def valid (bs : Blocks) : Bool := Id.run do
  if bs.length != 70602 then return false
  let mut count := Array.mkArray (1230 * 1230) (0 : UInt8)
  for row in bs do
    if row.length != 5 || row.eraseDups.length != 5 || !row.all (· < 1230) then return false
    for x in row do
      for y in row do
        if x != y then
          let k := 1230 * x + y
          if count.get! k != 0 then return false
          count := count.set! k 1
  for x in [:1230] do
    for y in [:1230] do
      let want : UInt8 := if x % 15 == y % 15 then 0 else 1
      if count.get! (1230 * x + y) != want then return false
  return true

theorem allPairs : valid schedule = true := by native_decide

#print axioms master82
#print axioms matrix
#print axioms grid7Keys
#print axioms fill6Keys
#print axioms fill4Keys
#print axioms td54Check
#print axioms allPairs

end Teams82

def main (args : List String) : IO Unit := do
  if let [file] := args then
    let data ← IO.FS.readFile file
    let lines := Teams82.schedule.map fun b =>
      String.intercalate " " ((b.toArray.qsort (· < ·)).toList.map toString)
    if lines.toArray.qsort (· < ·) != ((data.splitOn "\n").dropLast).toArray.qsort (· < ·) || !data.endsWith "\n" then
      throw (IO.userError "block list mismatch")
    IO.println "all rows match"
