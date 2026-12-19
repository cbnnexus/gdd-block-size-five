-- Lean 4.9.0, no external packages
import Lean
namespace Teams94
abbrev Blocks := List (List Nat)
def dm : Blocks := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 2, 5, 7, 9, 12, 4, 1, 14, 11, 3, 6, 8, 10, 13], [0, 6, 3, 14, 10, 7, 13, 4, 11, 2, 8, 5, 1, 12, 9], [0, 10, 6, 1, 11, 2, 7, 12, 3, 8, 13, 4, 14, 9, 5]]
def df : Blocks := [[0, 1, 15, 43, 50], [0, 2, 40, 10, 34], [0, 3, 16, 25, 20]]
def seeds : Blocks := [[0, 16, 203, 142, 236], [0, 17, 145, 157, 63], [0, 18, 140, 99, 218], [0, 19, 213, 208, 179], [0, 21, 42, 151, 78], [0, 22, 252, 59, 43], [0, 23, 242, 205, 149], [0, 24, 282, 241, 175], [0, 27, 52, 204, 281]]
def full : Blocks := [[0, 8, 32, 124, 73], [0, 130, 3, 127, 181], [0, 197, 205, 229, 89], [0, 22, 4, 125, 192], [135, 157, 139, 260, 57], [0, 48, 39, 119, 176], [135, 183, 174, 254, 41], [0, 114, 93, 232, 88], [135, 249, 228, 97, 223], [0, 6, 256, 221, 193], [135, 141, 121, 86, 58], [0, 2, 98, 211, 99], [135, 137, 233, 76, 234], [0, 10, 56, 257, 27], [135, 145, 191, 122, 162], [0, 16, 50, 86, 218], [135, 151, 185, 221, 83], [0, 62, 136, 169, 245], [135, 197, 1, 34, 110], [0, 44, 110, 233, 129], [135, 179, 245, 98, 264], [0, 12, 84, 239, 91], [135, 147, 219, 104, 226], [0, 42, 106, 153, 95], [135, 177, 241, 18, 230]]

-- Directed difference tests. An n-bit total with n ones from n
-- powers of two means there was no carry, hence no repeated exponent.
def complete (n : Nat) (ks : List Nat) : Bool :=
  ks.length == n && ks.all (· < n) &&
  ks.foldl (fun a k => a + 2^k) 0 == 2^n-1

def keys (bs : Blocks) (f : Nat → Nat → Nat) :=
  bs.bind fun b => b.bind fun x => (b.filter (· != x)).map (f x)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem diff61 : complete 60 (keys df fun x y => (60+y-x)%61) = true := by decide

def test15 : Bool :=
  dm.all (fun r => r.length == 15 && r.head! == 0) &&
  (List.range 5).all fun i => (List.range i).all fun j =>
    complete 15 ((List.range 15).map fun k =>
      (15+(dm.get! i).get! k-(dm.get! j).get! k)%15)

theorem matrix : test15 = true := by decide

-- Representatives of multiplication by 7 on nonzero residues mod 19
def idx {α : Type} : List α → (α → Bool) → Nat
  | [], _ => 0
  | a::l, p => if p a then 0 else idx l p + 1

def reps := [1,2,4,8,5,10]
def coset (d : Nat) := idx reps fun r => d == r || d == (7*r)%19 || d == (11*r)%19

def holePair (a b : Nat) :=
  if a == 14 then 28+b/7
  else if b == 14 then 26+a/7
  else if a/7 == b/7 then (7+b%7-a%7)%7-1+6*(a/7)
  else 12+7*(a/7)+(7+b%7-a%7)%7

def key (x y : Nat) :=
  if x/15 == y/15 || x%15 == y%15 then 180
  else 30*coset ((19+y/15-x/15)%19)+holePair (x%15) (y%15)

theorem gridKeys :
    (seeds.all fun b => b.length == 5 && b.all (· < 285)) = true ∧
    complete 180 (keys seeds key) = true := by decide

def grid5 : Blocks :=
  (List.range 14).bind fun c => (List.range 15).map fun j =>
    dm.enum.map fun r => 15*r.1+(r.2.get! (c+1)+j)%15

def grid19 : Blocks :=
  seeds.bind fun b => [1,7,11].bind fun a =>
  (List.range 19).bind fun t => (List.range 7).map fun u =>
    b.map fun x =>
      let y := x%15
      15*((a*(x/15)+t)%19) + (if y == 14 then 14 else 7*(y/7)+(y+u)%7)

def fill4 : Blocks :=
  let rows := df.bind fun b => (List.range 61).map fun s =>
    (b.map fun x => (x+s)%61).toArray.qsort (· < ·) |>.toList
  let g := rows.filter fun b => b.contains 0
  (rows.filter fun b => !(b.contains 0)).map fun b => b.map fun x =>
    let i := idx g (·.contains x)
    15*(idx (g.get! i) (· == x) - 1)+i

def fill18 : Blocks :=
  (full.bind fun b => (List.range 135).map fun t => b.map fun x => (x+2*t)%270) ++
  (List.range 27).map fun t => (List.range 5).map fun i => 2*t+54*i

def lift (ps : List Nat) (bs : Blocks) : Blocks :=
  bs.map fun b => b.map fun x => 15*(ps.get! (x/15))+x%15

def schedule : Blocks :=
  let line := fun (a b : Nat) => (List.range 5).map fun i => 19*i+(i*a+b)%19-1
  fill18 ++ ((List.range 19).bind fun a => lift ((line a 0).drop 1) fill4) ++
  ((List.range 19).bind fun a => (List.range 18).bind fun b => lift (line a (b+1)) grid5) ++
  ((List.range 4).bind fun i => lift ((List.range 19).map fun j => 18+i*19+j) grid19)

def valid (bs : Blocks) : Bool := Id.run do
  if bs.length != 92778 then return false
  let mut count := Array.mkArray (1410*1410) 0
  for row in bs do
    if row.length != 5 || row.eraseDups.length != 5 || !row.all (· < 1410) then return false
    for x in row do
      for y in row do
        if x != y then
          let k := 1410*x+y
          count := count.set! k (count.get! k + 1)
  for x in [:1410] do
    for y in [:1410] do
      if count.get! (1410*x+y) != (if x%15 == y%15 then 0 else 1) then return false
  return true

theorem allPairs : valid schedule = true := by native_decide
#print axioms diff61
#print axioms matrix
#print axioms gridKeys
#print axioms allPairs
end Teams94

def main (args : List String) : IO Unit := do
  if let [file] := args then
    let data ← IO.FS.readFile file
    let lines := Teams94.schedule.map fun b => String.intercalate " " (((b.toArray.qsort (· < ·)).toList.map toString))
    if lines.toArray.qsort (· < ·) != ((data.splitOn "\n").dropLast).toArray.qsort (· < ·) || !data.endsWith "\n" then
      throw (IO.userError "block list mismatch")
    IO.println "all rows match"
