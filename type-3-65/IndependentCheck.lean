-- Independent Lean 4.8.0 check (no mathlib) written by the checking session
-- (a different model family from the finder) from the definition and from
-- the rule in PROOF.md.  It shares no definitions with Design.lean.
--
-- Statement checked: the 1,872 blocks produced by my reading of the rule
-- are five-sets of points below 195, and the list of all unordered pairs
-- inside blocks, sorted, WITH repetition, is exactly the increasing list
-- of all pairs of points lying in different groups.  So every such pair
-- occurs exactly once and no pair inside a group occurs.  The groups are
-- 65 classes of size three.
--
-- `native_decide` trusts Lean's compiled evaluator (axiom Lean.ofReduceBool).
namespace IndependentCheck

def rows : List (List Nat) :=
  [[0, 48, 96, 144, 192],
   [111, 179, 165, 107, 180],
   [78, 82, 97, 159, 110],
   [27, 82, 55, 69, 137],
   [28, 86, 5, 52, 165],
   [88, 87, 108, 163, 193],
   [0, 131, 190, 100, 161],
   [0, 39, 138, 140, 147],
   [0, 103, 125, 143, 146],
   [0, 5, 114, 126, 134],
   [0, 11, 97, 123, 133],
   [0, 16, 118, 135, 168],
   [0, 45, 105, 130, 149]]

/-- shift by one inside each layer of 96, fix 192, exchange 193 and 194 -/
def T (x : Nat) : Nat :=
  if x < 96 then (x + 1) % 96
  else if x < 192 then 96 + (x - 96 + 1) % 96
  else if x = 193 then 194
  else if x = 194 then 193
  else x

/-- exchange the two layers -/
def S (x : Nat) : Nat :=
  if x < 96 then x + 96 else if x < 192 then x - 96 else x

/-- b, T b, T^2 b, ..., n blocks in all -/
def shifts : Nat -> List Nat -> List (List Nat)
  | 0, _ => []
  | n + 1, b => b :: shifts n (b.map T)

def blocks : List (List Nat) :=
  shifts 48 (rows.head!) ++
  (rows.drop 1).bind (shifts 96) ++
  (rows.drop 6).bind (fun r => shifts 96 (r.map S))

/-- the group of a point: index mod 32 inside each layer, and {192,193,194} -/
def grp (x : Nat) : Nat :=
  if x < 96 then x % 32 else if x < 192 then 32 + (x - 96) % 32 else 64

/-- code of the unordered pair {x,y} -/
def code (x y : Nat) : Nat := 195 * min x y + max x y

/-- the ten pairs of a block of five; anything else gives a sentinel that
    can never be wanted -/
def pairsOf : List Nat -> List Nat
  | [a, b, c, d, e] =>
      [code a b, code a c, code a d, code a e, code b c,
       code b d, code b e, code c d, code c e, code d e]
  | _ => [0]

def covered : List Nat :=
  ((blocks.bind pairsOf).toArray.qsort (fun a b => a < b)).toList

def wanted : List Nat :=
  (List.range 195).bind fun x =>
    ((List.range 195).filter fun y => x < y && grp x != grp y).map fun y => 195 * x + y

def groupsOK : Bool :=
  (List.range 195).all (fun x => grp x < 65) &&
  (List.range 65).all (fun c => ((List.range 195).filter (fun x => grp x == c)).length == 3)

def blocksOK : Bool :=
  blocks.length == 1872 &&
  blocks.all (fun b => b.length == 5 && b.all (fun x => x < 195))

def replicationOK : Bool :=
  (List.range 195).all fun x => (blocks.filter (fun b => b.contains x)).length == 48

theorem groups_ok : groupsOK = true := by native_decide
theorem blocks_ok : blocksOK = true := by native_decide
theorem wanted_count : wanted.length = 18720 := by native_decide
theorem replication_ok : replicationOK = true := by native_decide

/-- every pair from different groups exactly once, no pair from one group -/
theorem pairs_exactly_once : covered = wanted := by native_decide

#print axioms pairs_exactly_once
#eval (blocks.length, covered.length, wanted.length)

end IndependentCheck
