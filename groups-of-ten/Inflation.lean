-- Lean 4.9.0. Factor-five inflation for any design of type 10^27.
import Design27

namespace Inflation
open Design27

abbrev Base := Fin 270
abbrev Point := Fin 1350
abbrev Row := List Base
abbrev Param := Nat × Nat

-- Rank in increasing order, independent of the input row's order.
def rank (R : Row) (x : Base) := (R.filter (fun z => decide (z.val < x.val))).length

theorem rank_mono (R : Row) (x y : Base) (h : x.val < y.val) :
    rank R x ≤ rank R y ∧ (x ∈ R → rank R x < rank R y) := by
  unfold rank
  induction R with
  | nil => simp
  | cons z R ih =>
    simp only [List.filter, List.mem_cons, decide_eq_true_eq]
    split <;> split
    all_goals
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, List.length_cons] at *
      constructor
      · omega
      · rintro (rfl | hx)
        · omega
        · have := ih.2 hx
          omega

theorem rank_bound (R : Row) (x : Base) :
    rank R x ≤ R.length ∧ (x ∈ R → rank R x < R.length) := by
  unfold rank
  induction R with
  | nil => simp
  | cons z R ih =>
    simp only [List.filter, List.mem_cons, decide_eq_true_eq, List.length_cons]
    split
    all_goals
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, List.length_cons] at *
      constructor
      · omega
      · rintro (rfl | hx)
        · omega
        · have := ih.2 hx
          omega

theorem rank_ne (R : Row) (x y : Base) (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    rank R x ≠ rank R y := by
  have : x.val ≠ y.val := fun e => hne (Fin.ext e)
  by_cases h : x.val < y.val
  · exact Nat.ne_of_lt ((rank_mono R x y h).2 hx)
  · exact Ne.symm (Nat.ne_of_lt ((rank_mono R y x (by omega)).2 hy))

def digits := ascRangeAux 0 5
def params := orderedPairs digits
def digit (p : Param) (i : Nat) := (p.1 + i*p.2) % 5
def both (i j a b : Nat) (p : Param) :=
  decide (digit p i = a) && decide (digit p j = b)

-- Only the small affine array is checked by finite computation.
set_option maxHeartbeats 1800000 in
theorem affine_table :
    (digits.all fun i => digits.all fun j => digits.all fun a => digits.all fun b =>
      i == j || (params.filter (both i j a b)).length == 1) = true := by decide

theorem affine (i j a b : Nat) (hi : i < 5) (hj : j < 5) (ha : a < 5) (hb : b < 5)
    (hne : i ≠ j) : (params.filter (both i j a b)).length = 1 := by
  have h := affine_table
  simp only [digits, List.all_eq_true, mem_ascRangeAux, Nat.zero_le, true_and, Nat.zero_add,
    Bool.or_eq_true, beq_iff_eq] at h
  exact (h i hi j hj a ha b hb).resolve_left hne

def base (x : Point) : Base := ⟨x.val % 270, Nat.mod_lt _ (by decide)⟩
def copyNo (x : Point) := x.val / 270
def embed (R : Row) (p : Param) (z : Base) : Point :=
  ⟨z.val + 270 * digit p (rank R z), by
    have h := Nat.mod_lt (p.1 + rank R z*p.2) (by decide : 0 < 5)
    unfold digit
    omega⟩

theorem coords (R : Row) (p : Param) (z : Base) (x : Point) :
    embed R p z = x ↔ z = base x ∧ digit p (rank R z) = copyNo x := by
  simp only [Fin.ext_iff, embed, base, copyNo]
  omega

theorem embed_inj (R : Row) (p : Param) : ∀ x y, embed R p x = embed R p y → x = y := by
  intro x y h
  exact ((coords R p x _).mp h).1.trans ((coords R p y _).mp rfl).1.symm

theorem mem_row (R : Row) (p : Param) (x : Point) :
    x ∈ R.map (embed R p) ↔ base x ∈ R ∧ digit p (rank R (base x)) = copyNo x := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨rfl,hd⟩ := (coords R p z x).mp he
    exact ⟨hz,hd⟩
  · rintro ⟨hx,hd⟩
    exact ⟨_,hx,(coords R p _ x).mpr ⟨rfl,hd⟩⟩

def lifts (R : Row) := params.map fun p => R.map (embed R p)
def inflate (B : List Row) := bindL B lifts

def containsPair {α : Type} [DecidableEq α] (x y : α) (R : List α) : Bool :=
  decide (x ∈ R) && decide (y ∈ R)

theorem within_row (R : Row) (hR : R.length = 5) (x y : Point) (hne : x ≠ y) :
    ((lifts R).filter (containsPair x y)).length =
      if base x ≠ base y ∧ base x ∈ R ∧ base y ∈ R then 1 else 0 := by
  unfold lifts
  rw [filter_length_map]
  split
  · next h =>
    obtain ⟨hxy,hx,hy⟩ := h
    have hi := (rank_bound R (base x)).2 hx
    have hj := (rank_bound R (base y)).2 hy
    rw [hR] at hi hj
    have e : (fun p => containsPair x y (R.map (embed R p))) =
        both (rank R (base x)) (rank R (base y)) (copyNo x) (copyNo y) := by
      funext p
      simp only [containsPair, mem_row, hx, hy, true_and, both]
    rw [e]
    exact affine _ _ _ _ hi hj (by unfold copyNo; omega) (by unfold copyNo; omega)
      (rank_ne R _ _ hx hy hxy)
  · next h =>
    have e : (fun p => containsPair x y (R.map (embed R p))) = fun _ => false := by
      funext p
      apply Bool.eq_false_iff.mpr
      intro hp
      obtain ⟨hpx,hpy⟩ := Bool.and_eq_true _ _ |>.mp hp
      obtain ⟨hx,ex⟩ := (mem_row R p x).mp (of_decide_eq_true hpx)
      obtain ⟨hy,ey⟩ := (mem_row R p y).mp (of_decide_eq_true hpy)
      apply h
      refine ⟨?_,hx,hy⟩
      intro he
      rw [he] at ex
      exact hne (((coords R p (base y) x).mpr ⟨he.symm,ex⟩).symm.trans
        ((coords R p (base y) y).mpr ⟨rfl,ey⟩))
    rw [e]
    rfl

-- Distinct copies of the same person never occur together. For different
-- people, the multiplicity equals the multiplicity in the original design.
theorem all_rows (B : List Row) (hB : ∀ R ∈ B, R.length = 5)
    (x y : Point) (hne : x ≠ y) :
    ((inflate B).filter (containsPair x y)).length =
      if base x = base y then 0 else (B.filter (containsPair (base x) (base y))).length := by
  unfold inflate
  induction B with
  | nil => simp [bindL]
  | cons R B ih =>
    rw [bindL, List.filter_append, List.length_append,
        within_row R (hB R (List.Mem.head B)) x y hne,
        ih (fun r hr => hB r (List.Mem.tail R hr))]
    by_cases he : base x = base y
    · simp [he]
    · by_cases hx : base x ∈ R <;> by_cases hy : base y ∈ R <;>
        simp [he,hx,hy,containsPair,List.filter,Nat.add_comm]

theorem inflation (B : List Row) (h : Is5GDD 10 B) : Is5GDD 50 (inflate B) := by
  refine ⟨?_,?_,?_⟩
  · change (bindL B lifts).length = 87750
    rw [length_bindL]
    have len : ∀ R : Row, (lifts R).length = 25 := by
      intro R
      rw [lifts, List.length_map]
      rfl
    simp only [len, foldr_add_const, h.1]
  · intro row hr
    obtain ⟨R,hR,hr'⟩ := mem_bindL.mp hr
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr'
    exact ⟨(List.length_map _ _).trans (h.2.1 R hR).1,
      nodup_map_of_inj (embed_inj R p) (h.2.1 R hR).2⟩
  · intro x y hne
    change ((inflate B).filter (containsPair x y)).length = _
    rw [all_rows B (fun R hr => (h.2.1 R hr).1) x y hne]
    have grp (z : Point) : (base z).val % 27 = z.val % 27 := by
      unfold base
      simp only
      omega
    rw [← grp x, ← grp y]
    split
    · next e => simp [e]
    · next ne => exact h.2.2 _ _ ne

def small : List Row :=
  (developCyclic 135 starters).map fun b => b.map (twoLayerEnc 10 135 (by decide))

def large := inflate small

theorem valid_50 : Is5GDD 50 large := inflation small Design27.valid

theorem exists_50 : ∃ B : List (List (Fin 1350)), Is5GDD 50 B :=
  ⟨large, valid_50⟩

#print axioms exists_50
end Inflation
