import Reduction

/- Completeness of the lists of incident shapes at one point. -/
namespace Profiles
open Coloring
set_option autoImplicit false
variable {α β : Type}

abbrev Rows := List (Five × Nat)
abbrev Menu := List (List Nat)
def target (n : Five) (i : K) :=
  pack fun j => n.atK j * 2 + (if j=i then 5 else 0)

def options (i : K) (t : Five × Nat) (k : Nat) (v : Five) :=
  if t.1.atK i = 0 then [0] else
  (upto (min k t.2)).filter (fun m => colors.all (fun j => m * t.1.atK j ≤ v.atK j))

def consume (v s : Five) (m : Nat) := pack fun j => v.atK j - m*s.atK j

def generate (i : K) : Rows → Nat → Five → Menu
  | [], k, v => if k = 0 ∧ v = ⟨0,0,0,0,0⟩ then [[]] else []
  | t::ts, k, v =>
    (options i t k v).bind fun m =>
      (generate i ts (k-m) (consume v t.1 m)).map (m :: ·)

def digits (ts : Rows) (u : Assign) := ts.map fun t => u t.1
theorem produced (i : K) (ts : Rows) (k : Nat) (v : Five) (u : Assign)
    (hb : ∀ t, t ∈ ts → u t.1 ≤ t.2 ∧ (t.1.atK i = 0 → u t.1 = 0))
    (hk : count ts (fun t => u t.1) = k)
    (hv : ∀ j, count ts (fun t => u t.1 * t.1.atK j) = v.atK j) :
    digits ts u ∈ generate i ts k v := by
  induction ts generalizing k v with
  | nil =>
    rw [cn] at hk
    have e : v = ⟨0,0,0,0,0⟩ := by
      have h : v.atK = fun _ => 0 := funext fun j => (hv j).symm
      exact congrArg pack h
    simp [digits,generate,← hk,e]
  | cons t ts ih =>
    have ht := hb t (by simp)
    rw [cc] at hk
    simp only [cc] at hv
    rw [generate,List.mem_bind]
    refine ⟨u t.1,?_,List.mem_map.mpr ⟨digits ts u,?_,rfl⟩⟩
    · rw [options]
      split
      next e => simp [ht.2 e]
      next _ =>
        refine List.mem_filter.mpr ⟨inUpto (Nat.le_min.mpr ⟨by omega,ht.1⟩),?_⟩
        apply List.all_eq_true.mpr
        intro j _
        rw [decide_eq_true_eq,← hv]
        exact Nat.le_add_right .. 
    · apply ih
      · exact fun a ha => hb a (by simp [ha])
      · omega
      · intro j
        rw [consume,getPack,← hv,Nat.add_sub_cancel_left]

-- For each shape in a table there is one row with its full multiplicity.
def uniqueRows (p : Table) :=
  p.rows.all (fun t => decide (p.mult t.1 = t.2 ∧
    count p.rows (fun w => hit t.1 w.1) = 1))

def incident (L : List α) (S : α → Five) (x : W α) (s : Five) :=
  count L (fun b => x b * hit s (S b))

theorem countGe (L : List α) (f : W α) (b : α) (hb : b ∈ L) : f b ≤ count L f := by
  induction L with
  | nil => simp at hb
  | cons a L ih =>
    rw [cc]
    rcases List.mem_cons.mp hb with rfl|hm
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih hm) (Nat.le_add_left ..)

variable {p : Table} {S : α → Five} {L : List α}
theorem oneRow (hu : uniqueRows p) (hm : ∀ s, freq L S s = p.mult s)
    (b : α) (hb : b ∈ L) :
    count p.rows (fun t => hit (S b) t.1) = 1 := by
  by_cases e : ∃ t, t ∈ p.rows ∧ S b = t.1
  · obtain ⟨t,ht,h⟩ := e
    rw [h]
    have ok : p.mult t.1 = t.2 ∧ count p.rows (fun w => hit t.1 w.1) = 1 :=
      of_decide_eq_true (List.all_eq_true.mp hu _ ht)
    exact ok.2
  · have zero : p.mult (S b) = 0 := by
      apply allZero
      intro t ht
      have ne : t.1 ≠ S b := fun he => e ⟨t,ht,he.symm⟩
      simp [hit,ne]
    have le := countGe L (fun a => hit (S b) (S a)) b hb
    change hit (S b) (S b) ≤ freq L S (S b) at le
    rw [hm,zero] at le
    simp [hit] at le

theorem byRow (hu : uniqueRows p) (hm : ∀ s, freq L S s = p.mult s)
    (x : W α) (f : Five → Nat) :
    count p.rows (fun t => incident L S x t.1 * f t.1) =
    count L (fun b => x b * f (S b)) := by
  have e (s : Five) : incident L S x s * f s =
      count L (fun b => x b * f (S b) * hit (S b) s) := by
    rw [Nat.mul_comm,incident,← cmul]
    apply same
    intro b _
    by_cases h : S b = s
    · simp [hit,h,Nat.mul_comm]
    · simp [hit,h,Ne.symm h]
  simp only [e]
  rw [swapCounts]
  apply same
  intro b hb
  rw [cmul,oneRow hu hm b hb,Nat.mul_one]

theorem localMenu (hu : uniqueRows p) (hm : ∀ s, freq L S s = p.mult s)
    (x : W α) (i : K) (bit : ∀ b, b ∈ L → x b ≤ 1)
    (inc : ∀ b, b ∈ L → x b ≤ (S b).atK i) (deg : count L x = 7)
    (loc : ∀ j, inner L (fun b => (S b).atK j) x = (target p.n i).atK j) :
    digits p.rows (incident L S x) ∈ generate i p.rows 7 (target p.n i) := by
  apply produced
  · intro t ht
    constructor
    · have ok : p.mult t.1 = t.2 ∧ count p.rows (fun w => hit t.1 w.1) = 1 :=
        of_decide_eq_true (List.all_eq_true.mp hu _ ht)
      rw [← ok.1,← hm]
      unfold incident freq
      clear loc deg hm
      induction L with
      | nil => exact Nat.le_refl 0
      | cons b L ih =>
        rw [cc,cc]
        apply Nat.add_le_add
        · simpa using Nat.mul_le_mul_right (hit t.1 (S b)) (bit b (by simp))
        · exact ih (fun a ha => bit a (by simp [ha])) (fun a ha => inc a (by simp [ha]))
    · intro hz
      apply allZero
      intro b hb
      have h := inc b hb
      by_cases he : S b = t.1
      · rw [he,hz] at h
        rw [Nat.eq_zero_of_le_zero h,Nat.zero_mul]
      · simp [hit,he]
  · simpa only [Nat.mul_one,deg] using byRow hu hm x (fun _ => 1)
  · intro j
    rw [byRow hu hm x (fun s => s.atK j),← loc,Coloring.flip]
    rfl

end Profiles

