import Lean

namespace Plane58

abbrev Row := List (Nat × Nat)

def six : List Row :=
  let fixed := [2,4,10].map fun t =>
    (List.range 5).map fun i => (i,(4^i*t)%11)
  let extra : List Row :=
    [[(0,0),(1,10),(1,3),(5,8),(5,7)],
     [(0,0),(2,4),(4,10),(4,5),(4,1)],
     [(0,0),(2,2),(4,7),(4,6),(5,3)]]
  let rotated := extra.bind fun b => (List.range 5).map fun k =>
    b.map fun p => ((if p.1 < 5 then (p.1+k)%5 else 5), p.2*4^k)
  (fixed ++ rotated).bind fun b => (List.range 11).map fun t =>
    b.map fun p => (p.1,(p.2+t)%11)

def seven : List Row :=
  let reps : List Row :=
    [[(2,0),(3,1),(4,2),(5,9),(6,3)],
     [(1,0),(2,7),(4,3),(5,9),(6,6)],
     [(1,0),(2,10),(3,9),(5,4),(6,8)],
     [(1,0),(2,3),(3,8),(4,6),(6,4)],
     [(1,0),(2,2),(3,10),(4,7),(5,6)],
     [(0,0),(1,5),(2,2),(5,1),(6,7)],
     [(0,0),(1,1),(2,7),(4,2),(5,4)]]
  reps.bind fun r => (List.range 3).bind fun k =>
    (List.range 11).map fun t => r.map fun p =>
      (if p.1 == 6 then 6 else p.1/3*3+(p.1+k)%3, (p.2+t)%11)

def part (n : Nat) : List Row :=
  match n with
  | 5 => (List.range 10).bind fun a => (List.range 11).map fun t =>
    (List.range 5).map fun i => (i,(i*(a+1)+t)%11)
  | 6 => six
  | 7 => seven
  | 8 => [[0,1,3,7,59],[0,5,23,51,68],[0,8,21,35,47],[0,9,19,57,73]].bind
    fun b => (List.range 88).map fun t => b.map fun x => ((x+t)%88/11,(x+t)%11)
  | 9 => [[0,1,3,8,43],[0,4,24,34,53],[0,6,21,68,82],[0,12,25,51,83]].bind
    fun b => (List.range 99).map fun t => b.map fun x => ((x+t)%9,(x+t)%11)
  | _ => []

def mul (x y : Nat) : Nat :=
  let dbl := fun a : Nat => if a < 4 then a*2 else a*2 ^^^ 11
  x * (y%2) ^^^ dbl x * (y/2%2) ^^^ dbl (dbl x) * (y/4%2)

def points : Row :=
  ((List.range 8).bind fun x => ((List.range 8).filter fun y =>
    x == 0 || (y != mul x x && y != mul 2 (mul x x))).map fun y => (x,y))
  ++ (List.range 8).map fun m => (8,m)

def pieces : List (List Nat) :=
  let ids := List.range points.length
  ((List.range 9).map fun a => ids.filter fun r => (points.get! r).1 == a) ++
  ((List.range 8).bind fun m => (List.range 8).map fun t =>
    ids.filter fun r => let p := points.get! r
                        if p.1 == 8 then p.2 == m else p.2 == (mul m p.1 ^^^ t))

def blocks := pieces.bind fun ids =>
  (part ids.length).map fun b => b.map fun p => 11*ids.get! p.1 + p.2

-- Count every ordered pair, including the diagonal for replication.
def counts (bs : List (List Nat)) : Array Nat :=
  bs.foldl (fun a b => b.foldl (fun c i => b.foldl
    (fun d j => d.modify (638*i+j) (·+1)) c) a) (mkArray (638*638) 0)

def correct (bs : List (List Nat)) : Prop :=
  bs.length = 18502 ∧
  (bs.all fun b => b.length == 5 && b.eraseDups.length == 5 &&
    b.all (fun x => x < 638)) = true ∧
  (let c := counts bs
   ∀ x y : Fin 638, c[638*x.val+y.val]! =
     if x = y then 145 else if x.val%11 = y.val%11 then 0 else 1)

theorem check58 : correct blocks := by
  unfold correct
  native_decide

#print axioms check58
end Plane58
