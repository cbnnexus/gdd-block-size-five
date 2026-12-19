import Local

/- Render the C++ inputs from the explicit tables and the proved local
   enumeration. The order of the counts follows the order of p.rows. -/
namespace Profiles
open Coloring

def line (ns : List Nat) := String.intercalate " " (ns.map toString) ++ "\n"
def Five.list (v : Five) := [v.a,v.b,v.c,v.d,v.e]
def menuText (m : Menu) := line [m.length] ++ String.join (m.map line)
def render (idx : Nat) (p : Table) :=
  line ([idx] ++ p.n.list ++ [p.rows.length]) ++
  String.join (p.rows.map (fun t => line (t.1.list ++ [t.2]))) ++
  String.join (colors.map fun i => menuText (generate i p.rows 7 (target p.n i)))

def searchInput := String.join (tables.enum.map fun t => render t.1 t.2)

theorem noDuplicates : tables.all uniqueRows = true := by native_decide

variable {α β : Type} {P : List β} {L : List α} {A : β → W α}

def renamed (A : β → W α) (x y : G → β) (I : K → List G) (f : Relabel) (b : α) :=
  (blocks I (fun g => A (x g)) (fun g => A (y g)) b).act f

def offered (p : Table) (L : List α) (S : α → Five) (i : K) (v : W α) :=
  digits p.rows (incident L S v) ∈ generate i p.rows 7 (target p.n i)

/-- All cases and all local lists used by the search. No exclusion of
    the cases is assumed here or proved by this theorem. -/
theorem searchReduction (h : Packing P L A) (hl : L.length = 42) :
    ∃ (x y : G → β) (c : V G) (I : K → List G) (p : Table) (f : Relabel),
      Paired P (fun r s => inner L (A r) (A s)) x y ∧
      (∀ i, ClassOf c i (I i)) ∧ p ∈ tables ∧ Perm f ∧
      (sizes I).act f = p.n ∧
      (∀ s, freq L (renamed A x y I f) s = p.mult s) ∧
      ∀ (g : G) (i : K), c g = f i →
        offered p L (renamed A x y I f) i (A (x g)) ∧
        offered p L (renamed A x y I f) i (A (y g)) := by
  obtain ⟨x,y,c,I,p,f,t,hc,hp,hf,hs,hm⟩ := packingProfile h hl
  refine ⟨x,y,c,I,p,f,t,hc,hp,hf,hs,hm,?_⟩
  intro g i hi
  let X := fun g => A (x g)
  let Y := fun g => A (y g)
  let S := renamed A x y I f
  have hu := List.all_eq_true.mp noDuplicates _ hp
  have shapeEq (b : α) (j : K) : (S b).atK j = shape X Y (I (f j)) b := by
    simp only [S,renamed,Five.act,blocks,getPack,X,Y]
  have le (b : α) : X g b + Y g b ≤ (S b).atK i := by
    rw [shapeEq]
    exact countGe (I (f i)) (fun a => X a b + Y a b) g ((hc _).2 g |>.mpr hi)
  have eq (j : K) :
      inner L (fun b => (S b).atK j) (X g) = (target p.n i).atK j ∧
      inner L (fun b => (S b).atK j) (Y g) = (target p.n i).atK j := by
    have iff : g ∈ I (f j) ↔ j=i := by
      rw [(hc _).2,hi]
      exact ⟨fun e => hf.1 j i e.symm,fun e => e ▸ rfl⟩
    simp only [shapeEq,target,← hs,Five.act,sizes,getPack,← iff]
    exact localRows (incidenceCounts h hl t) (hc _).1 g
  have deg := (sizeBound h).2 hl
  constructor
  · exact localMenu hu hm (X g) i (h.bit _ (t.xm g))
      (fun b _ => Nat.le_trans (Nat.le_add_right ..) (le b))
      (deg _ (t.xm g)) (fun j => (eq j).1)
  · exact localMenu hu hm (Y g) i (h.bit _ (t.ym g))
      (fun b _ => Nat.le_trans (Nat.le_add_left ..) (le b))
      (deg _ (t.ym g)) (fun j => (eq j).2)

-- Regression tests. Dropping case 0, losing an identity and using an
-- invalid bound must all be detected without the C++ searches.
example : plan5.check (tables.drop 1) = false := by native_decide
example : { plan5 with rows := (plan5.rows.drop 1) }.valid = false := by native_decide
example : { plan10 with vars := ⟨⟨0,0,2,1,2⟩,0,0⟩ :: (plan10.vars.drop 1) }.valid = false := by
  native_decide
example : (plans.map fun q => (trials q.n q.vars).length) =
    [1,1,1,1,1,25,1,1,1,1,31250] := by native_decide

#print axioms searchReduction
end Profiles

def main : IO Unit := do
  let t ← IO.FS.readFile "profiles.txt"
  let actual := t.replace "\r\n" "\n"
  let expected := Profiles.searchInput
  if actual != expected then
    throw (IO.userError "profiles.txt differs from the certified shape and local tables")
  IO.println s!"profiles.txt matches Lean ({expected.length} characters with LF line endings)."
