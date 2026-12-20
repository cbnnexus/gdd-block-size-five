import Lean

/- Lean 4.9.0. No external packages. A point is a natural number.
   P lists each label once. T assigns team names. B lists 0/1 columns. -/
namespace Spectrum

def total {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + total l f

variable {α β : Type}

theorem agree (l : List α) (f h : α → Nat) (eq : ∀ a, a ∈ l → f a = h a) :
    total l f = total l h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total]
    rw [eq a (by simp), ih (fun x hx => eq x (by simp [hx]))]

theorem plus (l : List α) (f h : α → Nat) :
    total l (fun i => f i + h i) = total l f + total l h := by
  induction l <;> simp_all [total] <;> omega

theorem constant (l : List α) (n : Nat) :
    total l (fun _ => n) = l.length * n := by
  induction l <;> simp_all [total,Nat.succ_mul,Nat.add_comm]

theorem scale (l : List α) (f : α → Nat) (n : Nat) :
    total l (fun i => f i * n) = total l f * n := by
  induction l <;> simp_all [total,Nat.add_mul]

theorem exchange (l : List α) (m : List β) (f : α → β → Nat) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => simp [total, constant]
  | cons a l ih => simp only [total, plus, ih]

abbrev Block := Nat → Nat
def deg (B : List Block) (p : Nat) := total B (fun b => b p)
def together (B : List Block) (p q : Nat) := total B (fun b => b p * b q)

structure Design (g u : Nat) (P : List Nat) (T : Nat → Nat) (B : List Block) : Prop where
  size : P.length = g*u
  unique : ∀ p, p ∈ P → total P (fun q => if p = q then 1 else 0) = 1
  uniform : ∀ p, p ∈ P → total P (fun q => if T p = T q then 1 else 0) = g
  bit : ∀ b, b ∈ B → ∀ p, p ∈ P → b p ≤ 1
  five : ∀ b, b ∈ B → total P b = 5
  pairs : ∀ p, p ∈ P → ∀ q, q ∈ P → p ≠ q →
    together B p q = if T p = T q then 0 else 1

def ExistsDesign (g u : Nat) := ∃ P T B, Design g u P T B

variable {g u : Nat} {P : List Nat} {T : Nat → Nat} {B : List Block}

theorem replication (d : Design g u P T B) (hu : 6 ≤ u) (p : Nat) (hp : p ∈ P) :
    deg B p * 4 = g*(u-1) := by
  have row : total P (together B p) = deg B p * 5 := by
    unfold together deg
    rw [exchange P B (fun q b => b p * b q), ← scale]
    apply agree
    intro b hb
    simp only [Nat.mul_comm (b p),scale,d.five b hb]
  have eq : total P (together B p) + g = P.length + deg B p := by
    rw [← d.uniform p hp, ← plus, ← Nat.mul_one P.length, ← constant,
        ← Nat.one_mul (deg B p), ← d.unique p hp, ← scale, ← plus]
    apply agree
    intro q hq
    by_cases e : p = q
    · subst q
      have diag : together B p p = deg B p := by
        apply agree
        intro b hb
        have h := d.bit b hb p hp
        change b p * b p = b p
        rcases (show b p = 0 ∨ b p = 1 by omega) with h0|h0 <;> simp [h0]
      simp [diag,Nat.add_comm]
    · rw [d.pairs p hp q hq e]
      by_cases t : T p = T q <;> simp [e,t,d.unique p hp]
  rw [row,d.size] at eq
  have step : g*(u-1) + g = g*u := by
    rw [← Nat.mul_succ, show (u-1).succ = u by omega]
  omega

def Admissible (g u : Nat) := 4 ∣ g*(u-1) ∧ 20 ∣ g*g*u*(u-1)

theorem blockCount (d : Design g u P T B) (hu : 6 ≤ u) :
    g*g*u*(u-1) = 20*B.length := by
  have sum : total P (deg B) = B.length * 5 := by
    unfold deg
    rw [exchange P B (fun p b => b p), ← constant]
    exact agree B _ _ d.five
  have eq := agree P (fun p => deg B p * 4) (fun _ => g*(u-1)) (replication d hu)
  rw [scale,sum,constant,d.size] at eq
  calc
    _ = g*u*(g*(u-1)) := by ac_rfl
    _ = B.length*5*4 := eq.symm
    _ = _ := by omega

theorem necessary (hg : 0 < g) (hu : 6 ≤ u) (h : ExistsDesign g u) :
    Admissible g u := by
  obtain ⟨P,T,B,d⟩ := h
  have ne : P ≠ [] := by
    have hpos := Nat.mul_pos hg (show 0 < u by omega)
    rw [← d.size] at hpos
    intro e
    simp [e] at hpos
  obtain ⟨p,hp⟩ : ∃ p, p ∈ P := by
    cases P with
    | nil => contradiction
    | cons p l => exact ⟨p,by simp⟩
  exact ⟨⟨deg B p,by rw [Nat.mul_comm 4,replication d hu p hp]⟩,
    ⟨B.length,blockCount d hu⟩⟩

abbrev Key := Nat × Nat

def rectangle (gs us : List Nat) : List Key :=
  gs.bind fun a => us.map fun b => (a,b)

def possible : List Key :=
  rectangle [3] [65] ++ rectangle [2] [15,75,95,115] ++
  rectangle [6] [35,95] ++ rectangle [14,18,22,26,38,58] [11,15] ++
  rectangle [74,82,86,94] [15] ++ rectangle [10] [5,7,27,39,47] ++
  rectangle [50] [27]

def keys : List Key := [
  (2,75),(2,95),(2,115),(3,65),(6,35),(6,95),
  (10,7),(10,27),(10,39),(10,47),(14,11),(14,15),(18,11),(18,15),
  (22,11),(22,15),(26,11),(26,15),(38,11),(38,15),(50,27),
  (58,11),(58,15),(74,15),(82,15),(86,15),(94,15)]

def known : List Key := [(2,5),(2,11),(3,5),(6,5)]

-- Only the positive direction of the literature theorem is needed.
def Forbes := ∀ a b, 0 < a → 5 ≤ b → Admissible a b →
  (a,b) ∉ known → (a,b) ∉ possible → ExistsDesign a b

def Witnesses := ∀ k ∈ keys, ExistsDesign k.1 k.2

set_option maxRecDepth 4096 in
theorem coverage : possible.all (fun k =>
    decide (k.2 < 6 ∨ k = (2,15) ∨ k ∈ keys)) = true := by decide

theorem classification (literature : Forbes) (positive : Witnesses)
    (old : ¬ ExistsDesign 2 11) (external15 : ¬ ExistsDesign 2 15)
    (hg : 0 < g) (hu : 6 ≤ u) :
    ExistsDesign g u ↔ Admissible g u ∧ (g,u) ≠ (2,11) ∧ (g,u) ≠ (2,15) := by
  constructor
  · intro h
    refine ⟨necessary hg hu h, ?_, ?_⟩
    · intro eq
      cases eq
      exact old h
    · intro eq
      cases eq
      exact external15 h
  · rintro ⟨adm,h11,h15⟩
    by_cases ex : (g,u) ∈ possible
    · have hf := of_decide_eq_true (List.all_eq_true.mp coverage _ ex)
      rcases hf with small|bad|key
      · exact False.elim (Nat.not_lt_of_ge hu small)
      · exact False.elim (h15 bad)
      · exact positive (g,u) key
    · apply literature g u hg (by omega) adm _ ex
      simp [known] at h11 ⊢
      omega

#print axioms classification
end Spectrum
