-- Lean 4.9.0, no external packages
import Lean
namespace Teams22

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

-- 1. Nonabelian group G_165 = (Z_11 rtimes C_5) x Z_3 acting on 2 layers (330 points).
-- Encode g = (x, c, z) with x in 0..10, c in 0..4, z in 0..2 as 15*x + 3*c + z in 0..164.
-- Point p = 165*l + g in 0..329 has group = p % 15 = 3*c + z.
def pow4 (c : Nat) : Nat :=
  match c % 5 with
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 9
  | _ => 3

def gid (x c z : Nat) : Nat := 15 * x + 3 * c + z

def gMul (a b : Nat) : Nat :=
  let x1 := a / 15; let c1 := (a % 15) / 3; let z1 := a % 3
  let x2 := b / 15; let c2 := (b % 15) / 3; let z2 := b % 3
  gid ((x1 + pow4 c1 * x2) % 11) ((c1 + c2) % 5) ((z1 + z2) % 3)

def gInv (a : Nat) : Nat :=
  let x := a / 15; let c := (a % 15) / 3; let z := a % 3
  let ci := (5 - c) % 5
  let xi := (11 - (pow4 ci * x) % 11) % 11
  let zi := (3 - z) % 3
  gid xi ci zi

def act (a p : Nat) : Nat := 165 * (p / 165) + gMul a (p % 165)

-- Directed cross-group difference index in 0..615 (4 layer-pairs x 154 non-zero-team elements).
def nonZeroIdx (d : Nat) : Nat :=
  if d % 15 == 0 then 999 else d - d / 15 - 1

def diffKey (p q : Nat) : Nat :=
  let lp := p / 165; let gp := p % 165
  let lq := q / 165; let gq := q % 165
  let d := gMul (gInv gp) gq
  if d % 15 == 0 then 999 else 154 * (2 * lp + lq) + nonZeroIdx d

-- 2. Starters: 4 short orbits in layer 1 + 30 full orbits = 5,082 blocks.
def shortU : List Nat := [7, 8, 9, 6]

def shortStarter (u : Nat) : List Nat :=
  (List.range 5).map fun c => 165 + gid ((pow4 c * u) % 11) c 0

def fullStarters : Blocks := [
  [165, 328, 287, 119, 39], [165, 322, 269, 114, 4], [165, 312, 275, 78, 41],
  [165, 168, 227, 19, 58], [165, 293, 249, 146, 149], [165, 241, 329, 18, 159],
  [165, 246, 308, 131, 133], [165, 166, 290, 55, 81], [165, 247, 245, 68, 9],
  [165, 204, 203, 157, 1], [165, 327, 284, 158, 115], [165, 295, 306, 91, 42],
  [165, 191, 219, 47, 126], [165, 223, 258, 161, 139], [165, 294, 256, 108, 35],
  [165, 232, 226, 2, 44], [165, 267, 302, 144, 121], [165, 184, 236, 93, 87],
  [165, 197, 297, 61, 69], [165, 213, 221, 53, 70], [165, 260, 190, 6, 17],
  [165, 248, 310, 59, 28], [165, 176, 319, 98, 97],
  [165, 3, 122, 37, 72], [165, 88, 25, 142, 84], [165, 48, 101, 74, 16],
  [165, 107, 129, 116, 65],
  [0, 8, 39, 131, 162], [0, 16, 36, 116, 127], [0, 19, 68, 110, 153]
]

-- Kernel check: 4 short starters (4 directed diffs each = 16) + 30 full starters (20 directed diffs each = 600)
-- bijectively cover all 616 directed cross-group differences of G_165 x {0, 1}.
def testG165Keys : Bool :=
  let shortDiffs := shortU.bind fun u =>
    let b := shortStarter u
    (b.tail!).map (diffKey b.head!)
  let fullDiffs := keys fullStarters diffKey
  complete 616 (shortDiffs ++ fullDiffs)

theorem g165KeysCheck : testG165Keys = true := by decide

-- 3. Expand all 5,082 blocks (4 x 33 short + 30 x 165 full).
-- Each short starter is stabilized by a conjugate C_5 of order 5, so representatives
-- with c = 0 (11 * 3 = 33 elements of G_165) give its exact 33 distinct blocks.
def shortBlocks : Blocks :=
  shortU.bind fun u =>
    let base := shortStarter u
    (List.range 11).bind fun x =>
      (List.range 3).map fun z =>
        let a := gid x 0 z
        base.map (act a)

def fullBlocks : Blocks :=
  fullStarters.bind fun base =>
    (List.range 165).map fun a =>
      base.map (act a)

def schedule : Blocks := shortBlocks ++ fullBlocks

def valid (bs : Blocks) : Bool := Id.run do
  if bs.length != 5082 then return false
  let mut count := Array.mkArray (330 * 330) (0 : UInt8)
  for row in bs do
    if row.length != 5 || row.eraseDups.length != 5 || !row.all (· < 330) then return false
    for x in row do
      for y in row do
        if x != y then
          let k := 330 * x + y
          if count.get! k != 0 then return false
          count := count.set! k 1
  for x in [:330] do
    for y in [:330] do
      let want : UInt8 := if x % 15 == y % 15 then 0 else 1
      if count.get! (330 * x + y) != want then return false
  return true

theorem allPairs : valid schedule = true := by native_decide

#print axioms g165KeysCheck
#print axioms allPairs

end Teams22

def main (args : List String) : IO Unit := do
  if let [file] := args then
    let data ← IO.FS.readFile file
    let lines := Teams22.schedule.map fun b =>
      String.intercalate " " ((b.toArray.qsort (· < ·)).toList.map toString)
    if lines.toArray.qsort (· < ·) != ((data.splitOn "\n").dropLast).toArray.qsort (· < ·) || !data.endsWith "\n" then
      throw (IO.userError "block list mismatch")
    IO.println "all rows match"
