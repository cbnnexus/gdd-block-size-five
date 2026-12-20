import Spectrum
import Input

/- Link the counting proof to Profiles.searchReduction from the pinned
   type-2-15 package. The external hypothesis is emptiness at each table. -/
namespace Spectrum
open Coloring Profiles

theorem onceOnly (P : List Nat)
    (h : ∀ p, p ∈ P → total P (fun q => if p = q then 1 else 0) = 1) :
    distinct P := by
  induction P with
  | nil => exact True.intro
  | cons a l ih =>
    have zero := h a (by simp)
    simp [total] at zero
    have miss : a ∉ l := by
      clear ih h
      induction l with
      | nil => simp
      | cons b l ih =>
        by_cases e : a = b
        · simp [total,e] at zero
          omega
        · simp [total,e] at zero
          simp [e,ih zero]
    refine ⟨miss,ih ?_⟩
    intro p hp
    have e : p ≠ a := by intro eq; exact miss (eq ▸ hp)
    simpa [total,e] using h p (by simp [hp])

def incidence (p : Nat) (b : Block) := b p

theorem asPacking {P T B} (d : Design 2 15 P T B) : Packing P B incidence := by
  refine ⟨d.size, onceOnly P d.unique, fun p hp b hb => d.bit b hb p hp, ?_, ?_⟩
  · intro b hb
    have eq : ∀ l : List Nat, count l b = total l b := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => rw [cc,total,ih]
    exact (eq P).trans (d.five b hb)
  · intro p hp q hq hne
    have eq : ∀ l, inner l (incidence p) (incidence q) = together l p q := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [inn,ih]
        rfl
    rw [eq,d.pairs p hp q hq (Ne.symm hne)]
    split <;> decide

-- External theorem needed from the exhaustive searches. A realization
-- includes both the global shape multiplicities and all local menus.
def EmptyTables := ∀ t ∈ tables, ∀ (P : List Nat) (B : List Block),
    Packing P B incidence → B.length = 42 →
    ∀ (x y : G → Nat) (c : V G) (I : K → List G) (f : Relabel),
    Paired P (fun a b => inner B (incidence a) (incidence b)) x y →
    (∀ i, ClassOf c i (I i)) → Perm f → (sizes I).act f = t.n →
    (∀ s, freq B (renamed incidence x y I f) s = t.mult s) →
    (∀ a i, c a = f i →
      offered t B (renamed incidence x y I f) i (incidence (x a)) ∧
      offered t B (renamed incidence x y I f) i (incidence (y a))) → False

theorem fifteen (outside : EmptyTables) : ¬ ExistsDesign 2 15 := by
  rintro ⟨P,T,B,d⟩
  have n : B.length = 42 := by
    have := blockCount d (by decide)
    omega
  have pk := asPacking d
  obtain ⟨x,y,c,I,t,f,pair,cls,mem,perm,sz,mults,menus⟩ := searchReduction pk n
  exact outside t mem P B pk n x y c I f pair cls perm sz mults menus

theorem combined {g u : Nat} (literature : Forbes) (positive : Witnesses)
    (old : ¬ ExistsDesign 2 11) (outside : EmptyTables) (hg : 0 < g) (hu : 6 ≤ u) :
    ExistsDesign g u ↔ Admissible g u ∧ (g,u) ≠ (2,11) ∧ (g,u) ≠ (2,15) :=
  classification literature positive old (fifteen outside) hg hu

#print axioms combined
end Spectrum
