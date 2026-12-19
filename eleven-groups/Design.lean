import Lean

namespace Eleven

def translate (n t x : Nat) := x / n * n + (x + t) % n

def blocks (g : Nat) (rows : List (List Nat)) :=
  let n := 11*g/2
  let extra := (rows.drop 4).map fun r => r.map fun x => (x+n) % (2*n)
  (rows ++ extra).bind fun r =>
    (List.range n).map fun t => r.map (translate n t)

def design (g : Nat) (B : List (List Nat)) : Prop :=
  B.length = 11*g*g/2 ∧
  (B.all fun b => b.length == 5 && b.eraseDups.length == 5 &&
    b.all (fun x => x < 11*g)) = true ∧
  ∀ x : Fin (11*g),
    let seen := B.filter fun b => b.contains x.val
    seen.length = 5*g/2 ∧
    ∀ y : Fin (11*g), x.val ≠ y.val →
      (seen.filter fun b => b.contains y.val).length =
        if x.val % 11 = y.val % 11 then 0 else 1

def rows14 : List (List Nat) :=
  [[56,57,48,51,88], [0,45,98,93,101], [0,46,131,140,146],
   [0,15,106,138,137], [0,78,80,90,118], [0,89,115,119,139],
   [0,25,82,96,152], [0,34,81,129,145], [0,84,103,126,144]]

def rows18 : List (List Nat) :=
  [[18,83,56,76,146], [72,47,191,126,119], [54,70,167,185,106],
   [90,9,191,117,175], [0,168,117,122,116], [0,120,139,141,149],
   [0,24,104,188,191], [0,107,111,142,170], [0,9,102,145,159],
   [0,103,140,172,185], [0,39,100,123,173]]

theorem direct14 : design 14 (blocks 14 rows14) := by
  unfold design
  native_decide

theorem direct18 : design 18 (blocks 18 rows18) := by
  unfold design
  native_decide

theorem existence : (∃ B, design 14 B) ∧ (∃ B, design 18 B) :=
  ⟨⟨_, direct14⟩, ⟨_, direct18⟩⟩

#print axioms existence

end Eleven
