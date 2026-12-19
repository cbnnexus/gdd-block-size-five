-- Lean 4.9.0, no external packages
import Lean
namespace Teams38

abbrev Blocks := List (List Nat)

-- Complete coverage test: n distinct values in 0 .. n-1 occur once each iff
-- sum of 2^k equals 2^n - 1 from n terms < n.
def complete (n : Nat) (ks : List Nat) : Bool :=
  ks.length == n && ks.all (· < n) &&
  ks.foldl (fun a k => a + 2^k) 0 == 2^n - 1

def keys (bs : Blocks) (f : Nat → Nat → Nat) : List Nat :=
  bs.bind fun b => b.bind fun x => (b.filter (· != x)).map (f x)

set_option maxRecDepth 65000
set_option maxHeartbeats 4000000

-- 1. Arithmetic in GF(16) = F_2[X] / (X^4 + X + 1) and G_480 = Z_3 x Z_2 x (F_16 rtimes C_5).
-- Encode g = (z, c, p, v) with t = 5*z + c in 0..14, p in 0..1, v in 0..15 as
--   g = 32 * t + 16 * p + v  in 0..479.
def gf16Step (a : Nat) : Nat :=
  if a < 8 then 2 * a else (2 * a) ^^^ 19

def gf16Mul (a b : Nat) : Nat :=
  let s0 := if b % 2 == 1 then a else 0
  let a1 := gf16Step a
  let s1 := if (b / 2) % 2 == 1 then s0 ^^^ a1 else s0
  let a2 := gf16Step a1
  let s2 := if (b / 4) % 2 == 1 then s1 ^^^ a2 else s1
  let a3 := gf16Step a2
  if (b / 8) % 2 == 1 then s2 ^^^ a3 else s2

def w3Pow (c : Nat) : Nat :=
  match c % 5 with
  | 0 => 1
  | 1 => 8
  | 2 => 12
  | 3 => 10
  | _ => 15

def testGF16 : Bool :=
  (List.range 16).all (fun a => (List.range 16).all (fun b =>
    gf16Mul a b < 16 && gf16Mul a b == gf16Mul b a &&
    (List.range 16).all fun c => gf16Mul (gf16Mul a b) c == gf16Mul a (gf16Mul b c) &&
      gf16Mul a (b ^^^ c) == (gf16Mul a b ^^^ gf16Mul a c))) &&
  w3Pow 0 == 1 && w3Pow 1 == 8 && w3Pow 2 == gf16Mul 8 8 &&
  w3Pow 3 == gf16Mul (w3Pow 2) 8 && w3Pow 4 == gf16Mul (w3Pow 3) 8 &&
  gf16Mul (w3Pow 4) 8 == 1

theorem gf16Check : testGF16 = true := by decide

def gEnc (z c p v : Nat) : Nat := 32 * (5 * z + c) + 16 * p + v

def gMul (x y : Nat) : Nat :=
  let t1 := x / 32; let z1 := t1 / 5; let c1 := t1 % 5; let p1 := (x / 16) % 2; let v1 := x % 16
  let t2 := y / 32; let z2 := t2 / 5; let c2 := t2 % 5; let p2 := (y / 16) % 2; let v2 := y % 16
  gEnc ((z1 + z2) % 3) ((c1 + c2) % 5) ((p1 + p2) % 2) (v1 ^^^ gf16Mul (w3Pow c1) v2)

def gInv (x : Nat) : Nat :=
  let t := x / 32; let z := t / 5; let c := t % 5; let p := (x / 16) % 2; let v := x % 16
  let iz := (3 - z) % 3; let ic := (5 - c) % 5
  gEnc iz ic p (gf16Mul (w3Pow ic) v)

-- Directed cross-group difference index in 0..447 (elements of G_480 with team != 0).
def diffKey (x y : Nat) : Nat :=
  let d := gMul (gInv x) y
  if d / 32 == 0 then 999 else d - 32

-- 2. Starters in G_480: 4 short orbits, 9 full ordinary orbits, 21 mixed orbits.
def shortU : List Nat := [13, 4, 9, 10]

def shortStarter (u : Nat) : List Nat :=
  (List.range 5).map fun c => gEnc 0 c 0 (gf16Mul (w3Pow c) u)

def ordStarters : Blocks := [
  [0, 38, 85, 292, 449],
  [0, 32, 76, 213, 432],
  [0, 33, 70, 103, 349],
  [0, 36, 111, 238, 477],
  [0, 41, 308, 372, 436],
  [0, 73, 178, 271, 367],
  [0, 35, 198, 357, 450],
  [0, 39, 327, 363, 420],
  [0, 46, 262, 388, 461]
]

def mixStarters : List (Nat × List Nat) := [
  (0, [99, 293, 186, 346]), (0, [174, 331, 84, 284]), (0, [78, 352, 120, 471]),
  (0, [47, 421, 240, 377]), (0, [202, 391, 308, 446]), (0, [129, 236, 49, 218]),
  (0, [261, 455, 152, 403]),
  (1, [77, 300, 61, 215]), (1, [224, 321, 186, 438]), (1, [111, 429, 310, 476]),
  (1, [270, 353, 120, 404]), (1, [134, 384, 273, 348]), (1, [34, 205, 83, 380]),
  (1, [167, 457, 149, 246]),
  (2, [132, 326, 61, 310]), (2, [40, 448, 87, 434]), (2, [229, 359, 273, 410]),
  (2, [171, 399, 214, 372]), (2, [260, 417, 113, 189]), (2, [64, 290, 250, 339]),
  (2, [97, 207, 158, 465])
]

-- Check that for each h in 0..2, the 7 mixed starters partition the 28 (team != 0, p) slots
-- and have 4 distinct teams in each block.
def testMixedSlots : Bool :=
  (List.range 3).all fun h =>
    let bs := (mixStarters.filter fun p => p.1 == h).map (·.2)
    bs.length == 7 &&
    bs.all (fun b => b.length == 4 && b.all (· < 480) && (b.map (· / 32)).eraseDups.length == 4) &&
    complete 28 (bs.bind fun b => b.map fun x => if x / 32 == 0 then 99 else 2 * (x / 32 - 1) + (x / 16) % 2)

theorem mixedSlotsCheck : testMixedSlots = true := by decide

-- Check that the 4 short starters (each contributing 4 directed diffs from element 0),
-- 9 ordinary starters (20 directed diffs each), and 21 mixed starters (12 directed diffs each)
-- cover all 448 directed cross-group differences of G_480 once each (16 + 180 + 252 = 448).
def testG480Keys : Bool :=
  let shortDiffs := shortU.bind fun u =>
    let b := shortStarter u
    let x0 := b.head!
    (b.tail!).map (diffKey x0)
  let ordDiffs := keys ordStarters diffKey
  let mixDiffs := keys (mixStarters.map (·.2)) diffKey
  complete 448 (shortDiffs ++ ordDiffs ++ mixDiffs)

theorem g480KeysCheck : testG480Keys = true := by decide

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

-- 4. Expand the full 15,162-block design on 0..569 (groups x mod 15).
def ordLabel (g : Nat) : Nat := 15 * (g % 32) + g / 32
def extLabel (t h p : Nat) : Nat := 480 + 15 * (2 * h + p) + t

-- For each short starter, its stabilizer is a conjugate C_5 of order 5, so representatives
-- with c = 0 (3 * 2 * 16 = 96 elements of G_480) give the exact 96 distinct blocks of its orbit.
def shortBlocks : Blocks :=
  shortU.bind fun u =>
    let base := shortStarter u
    (List.range 3).bind fun z =>
      (List.range 2).bind fun p =>
        (List.range 16).map fun v =>
          let a := gEnc z 0 p v
          base.map fun x => ordLabel (gMul a x)

def ordBlocks : Blocks :=
  ordStarters.bind fun base =>
    (List.range 480).map fun a =>
      base.map fun x => ordLabel (gMul a x)

def mixBlocks : Blocks :=
  mixStarters.bind fun (h, base) =>
    (List.range 480).map fun a =>
      extLabel (a / 32) h ((a / 16) % 2) :: base.map fun x => ordLabel (gMul a x)

def extraBlocks : Blocks :=
  fill6.map fun b => b.map (· + 480)

def schedule : Blocks :=
  shortBlocks ++ ordBlocks ++ mixBlocks ++ extraBlocks

def valid (bs : Blocks) : Bool := Id.run do
  if bs.length != 15162 then return false
  let mut count := Array.mkArray (570 * 570) (0 : UInt8)
  for row in bs do
    if row.length != 5 || row.eraseDups.length != 5 || !row.all (· < 570) then return false
    for x in row do
      for y in row do
        if x != y then
          let k := 570 * x + y
          if count.get! k != 0 then return false
          count := count.set! k 1
  for x in [:570] do
    for y in [:570] do
      let want : UInt8 := if x % 15 == y % 15 then 0 else 1
      if count.get! (570 * x + y) != want then return false
  return true

theorem allPairs : valid schedule = true := by native_decide

#print axioms gf16Check
#print axioms mixedSlotsCheck
#print axioms g480KeysCheck
#print axioms fill6Keys
#print axioms allPairs

end Teams38

def main (args : List String) : IO Unit := do
  if let [file] := args then
    let data ← IO.FS.readFile file
    let lines := Teams38.schedule.map fun b =>
      String.intercalate " " ((b.toArray.qsort (· < ·)).toList.map toString)
    if lines.toArray.qsort (· < ·) != ((data.splitOn "\n").dropLast).toArray.qsort (· < ·) || !data.endsWith "\n" then
      throw (IO.userError "block list mismatch")
    IO.println "all rows match"
