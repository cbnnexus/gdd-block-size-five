-- Lean 4.8.0, no mathlib. The first theorem checks the definition directly.
-- A second certificate checks a pair encoding by kernel reduction.
import Lean
namespace Seating

def short : List Nat := [0,48,96,144,192]
def single : List (List Nat) :=
  [[111,179,165,107,180], [78,82,97,159,110],
   [27,82,55,69,137], [28,86,5,52,165], [88,87,108,163,193]]
def paired : List (List Nat) :=
  [[0,131,190,100,161], [0,39,138,140,147], [0,103,125,143,146],
   [0,5,114,126,134], [0,11,97,123,133], [0,16,118,135,168],
   [0,45,105,130,149]]

def move (t x : Nat) : Nat :=
  if x < 192 then 96 * (x / 96) + (x + t) % 96
  else if x = 192 then 192 else 193 + (x - 193 + t) % 2

def orbit (n : Nat) (r : List Nat) :=
  (List.range n).map fun t => r.map (move t)

def chunks :=
  orbit 48 short :: ((single ++ paired.bind (fun r =>
    [r, r.map fun x => (x + 96) % 192])).map (orbit 96))

def team (x : Nat) := if x < 192 then 32 * (x / 96) + x % 32 else 64

def design (B : List (List Nat)) : Prop :=
  B.length = 1872 ∧
  (B.all fun b => b.length == 5 && b.eraseDups.length == 5 &&
    b.all (fun x => x < 195)) = true ∧
  ∀ x : Fin 195, let seen := B.filter fun b => b.contains x.val
                 seen.length = 48 ∧
                 ∀ y : Fin 195, x.val ≠ y.val →
                   (seen.filter fun b => b.contains y.val).length =
                     if team x.val = team y.val then 0 else 1

theorem direct : design chunks.join := by
  unfold design
  native_decide

theorem existence : ∃ B, design B := ⟨_, direct⟩
#print axioms existence

-- Ordered pairs have bit index 195*x+y. With five distinct teams each
-- row contributes exactly twenty distinct bits. OR records the support.
-- Equality of SUM and OR rules out all repeated contributions.
def bits (xs : List Nat) := xs.foldr (fun x a => (1 <<< x) ||| a) (0 : Nat)

def mask (r : List Nat) : Nat :=
  let s := bits r
  r.foldr (fun x a => ((s ^^^ (1 <<< x)) <<< (195 * x)) ||| a) 0

def collect (op : Nat → Nat → Nat) :=
  chunks.foldr (fun c a => op (c.foldr (fun r b => op (mask r) b) 0) a) 0

def required : Nat :=
  (List.range 195).foldr (fun x a =>
    let neighbors := (List.range 195).filter fun y => !(Nat.beq (team x) (team y))
    (bits neighbors <<< (195 * x)) ||| a) 0

def distinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (Nat.beq x)) && distinct xs

def certificate : Bool :=
  Nat.beq (chunks.foldr (fun c a => c.length + a) 0) 1872 &&
  chunks.all (fun c => c.all fun r => Nat.beq r.length 5 &&
    r.all (fun x => Nat.blt x 195) && distinct (r.map team)) &&
  Nat.beq (collect Nat.lor) required &&
  Nat.beq (collect Nat.add) required

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem encoded : certificate = true := by decide
#print axioms encoded

end Seating
