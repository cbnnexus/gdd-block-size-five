
-- Lean 4.9.0, core only. Directed differences for type 18^15.
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def rows : List (List Nat) := [
  [0, 8, 32, 124, 73],[0, 130, 3, 127, 181],[0, 197, 205, 229, 89],[0, 22, 4, 125, 192],[135, 157, 139, 260, 57],[0, 48, 39, 119, 176],[135, 183, 174, 254, 41],[0, 114, 93, 232, 88],[135, 249, 228, 97, 223],[0, 6, 256, 221, 193],
  [135, 141, 121, 86, 58],[0, 2, 98, 211, 99],[135, 137, 233, 76, 234],[0, 10, 56, 257, 27],[135, 145, 191, 122, 162],[0, 16, 50, 86, 218],[135, 151, 185, 221, 83],[0, 62, 136, 169, 245],[135, 197, 1, 34, 110],[0, 44, 110, 233, 129],
  [135, 179, 245, 98, 264],[0, 12, 84, 239, 91],[135, 147, 219, 104, 226],[0, 42, 106, 153, 95],[135, 177, 241, 18, 230]]
def inv : List (List (Nat × Nat × Nat)) := [[
  (0, 0, 0),(11, 2, 4),(11, 0, 1),(1, 0, 2),(3, 0, 2),(7, 4, 2),(9, 0, 1),(21, 2, 4),(0, 0, 1),(6, 2, 1),
  (13, 0, 1),(24, 4, 2),(21, 0, 1),(14, 3, 0),(9, 2, 0),(0, 0, 0),(15, 0, 1),(13, 1, 4),(3, 2, 1),(19, 2, 4),
  (9, 2, 1),(8, 2, 1),(3, 0, 1),(14, 3, 1),(0, 1, 2),(18, 4, 0),(7, 4, 1),(13, 0, 4),(10, 4, 3),(14, 4, 2),
  (0, 0, 0),(22, 3, 0),(0, 0, 2),(17, 2, 3),(15, 1, 2),(10, 3, 2),(15, 2, 3),(20, 3, 0),(7, 3, 0),(5, 0, 2),
  (14, 3, 4),(0, 2, 4),(23, 0, 1),(22, 3, 1),(19, 0, 1),(0, 0, 0),(13, 1, 2),(23, 2, 3),(5, 0, 1),(10, 3, 0),
  (15, 0, 2),(1, 1, 4),(15, 4, 0),(23, 1, 4),(0, 0, 0),(10, 3, 1),(13, 0, 2),(6, 3, 4),(24, 4, 3),(12, 3, 0),
  (0, 0, 0),(12, 3, 1),(17, 0, 1),(10, 4, 2),(23, 1, 2),(0, 1, 4),(19, 1, 2),(4, 3, 4),(15, 4, 1),(14, 3, 2),
  (15, 1, 3),(5, 1, 3),(21, 1, 2),(0, 0, 4),(17, 1, 2),(0, 0, 0),(18, 3, 4),(10, 4, 0),(3, 4, 0),(21, 1, 4),
  (6, 2, 3),(20, 3, 1),(3, 4, 2),(10, 4, 1),(21, 0, 2),(19, 1, 4),(15, 0, 3),(18, 4, 1),(7, 0, 4),(2, 0, 4),
  (0, 0, 0),(21, 0, 4),(0, 2, 3),(7, 0, 2),(5, 4, 0),(23, 0, 4),(11, 1, 2),(11, 1, 4),(11, 0, 2),(11, 0, 4),
  (3, 4, 1),(18, 3, 0),(15, 4, 2),(3, 1, 3),(20, 4, 3),(0, 0, 0),(23, 0, 2),(17, 1, 3),(0, 0, 0),(17, 2, 4),
  (19, 0, 2),(23, 1, 3),(12, 4, 3),(11, 2, 3),(7, 0, 1),(22, 3, 2),(0, 1, 3),(24, 3, 0),(7, 1, 3),(5, 0, 3),
  (0, 0, 0),(3, 2, 3),(22, 3, 4),(19, 2, 3),(0, 0, 3),(3, 0, 3),(7, 3, 4),(1, 0, 3),(5, 1, 4),(19, 0, 4),
  (1, 0, 1),(7, 3, 2),(15, 3, 4),(5, 4, 2),(17, 2, 0),(0, 0, 0),(17, 0, 2),(6, 2, 4),(15, 4, 3),(8, 2, 3),
  (1, 1, 0),(20, 4, 0),(5, 4, 1),(1, 1, 2),(7, 4, 3),(4, 3, 0),(0, 3, 0),(20, 3, 2),(22, 4, 3),(4, 3, 2),
  (0, 0, 0),(6, 3, 0),(7, 3, 1),(23, 0, 3),(0, 3, 1),(21, 2, 3),(7, 1, 0),(12, 3, 2),(12, 3, 4),(24, 3, 1),
  (19, 2, 0),(18, 4, 2),(0, 0, 0),(18, 3, 1),(23, 2, 0),(0, 0, 0),(20, 3, 4),(4, 3, 1),(15, 2, 4),(17, 0, 3),
  (3, 1, 4),(12, 4, 0),(11, 2, 0),(12, 4, 1),(11, 2, 1),(24, 4, 0),(5, 0, 4),(8, 2, 0),(0, 3, 2),(22, 4, 0),
  (0, 0, 0),(1, 0, 4),(7, 4, 0),(17, 1, 4),(15, 3, 0),(20, 4, 1),(21, 2, 0),(9, 1, 4),(3, 2, 4),(19, 1, 3),
  (6, 3, 2),(22, 4, 1),(3, 0, 4),(9, 0, 4),(18, 4, 3),(0, 0, 0),(17, 2, 1),(2, 0, 1),(21, 2, 1),(6, 3, 1),
  (15, 3, 1),(13, 2, 3),(15, 1, 4),(3, 4, 3),(19, 2, 1),(2, 0, 2),(23, 2, 1),(9, 2, 4),(17, 1, 0),(11, 1, 3),
  (0, 0, 0),(11, 0, 3),(24, 3, 4),(5, 4, 3),(13, 2, 0),(9, 1, 3),(0, 0, 0),(24, 4, 1),(15, 0, 4),(0, 3, 4),
  (15, 2, 0),(9, 0, 3),(5, 1, 0),(24, 3, 2),(13, 2, 1),(0, 0, 0),(19, 1, 0),(21, 1, 3),(23, 1, 0),(2, 0, 3),
  (14, 4, 3),(6, 2, 0),(7, 0, 3),(19, 0, 3),(15, 3, 2),(9, 2, 3),(15, 2, 1),(18, 3, 2),(0, 2, 0),(21, 0, 3),
  (0, 0, 0),(13, 2, 4),(10, 3, 4),(14, 4, 0),(7, 1, 4),(17, 0, 4),(0, 2, 1),(13, 1, 3),(3, 1, 0),(7, 1, 2),
  (9, 1, 2),(20, 4, 2),(3, 1, 2),(14, 4, 1),(15, 1, 0),(0, 0, 0),(9, 0, 2),(13, 0, 3),(21, 1, 0),(23, 2, 4),
  (13, 1, 0),(5, 1, 2),(0, 1, 0),(22, 4, 2),(9, 1, 0),(8, 2, 4),(3, 2, 0),(1, 1, 3),(11, 1, 0),(12, 4, 2)],[
  (0, 0, 0),(12, 2, 4),(12, 0, 1),(1, 3, 1),(4, 0, 2),(8, 4, 2),(10, 0, 1),(22, 2, 4),(2, 1, 2),(5, 2, 1),
  (14, 0, 1),(23, 4, 2),(22, 0, 1),(13, 3, 0),(10, 2, 0),(0, 0, 0),(16, 0, 1),(14, 1, 4),(4, 2, 1),(20, 2, 4),
  (10, 2, 1),(7, 2, 1),(4, 0, 1),(13, 3, 1),(2, 2, 3),(17, 4, 0),(8, 4, 1),(14, 0, 4),(9, 4, 3),(13, 4, 2),
  (0, 0, 0),(21, 3, 0),(2, 1, 3),(18, 2, 3),(16, 1, 2),(9, 3, 2),(16, 2, 3),(19, 3, 0),(8, 3, 0),(6, 0, 2),
  (13, 3, 4),(2, 3, 0),(24, 0, 1),(21, 3, 1),(20, 0, 1),(0, 0, 0),(14, 1, 2),(24, 2, 3),(6, 0, 1),(9, 3, 0),
  (16, 0, 2),(0, 4, 3),(16, 4, 0),(24, 1, 4),(1, 3, 4),(9, 3, 1),(14, 0, 2),(5, 3, 4),(23, 4, 3),(11, 3, 0),
  (0, 0, 0),(11, 3, 1),(18, 0, 1),(9, 4, 2),(24, 1, 2),(2, 2, 0),(20, 1, 2),(3, 3, 4),(16, 4, 1),(13, 3, 2),
  (16, 1, 3),(6, 1, 3),(22, 1, 2),(2, 1, 0),(18, 1, 2),(0, 0, 0),(17, 3, 4),(9, 4, 0),(4, 4, 0),(22, 1, 4),
  (5, 2, 3),(19, 3, 1),(4, 4, 2),(9, 4, 1),(22, 0, 2),(20, 1, 4),(16, 0, 3),(17, 4, 1),(8, 0, 4),(1, 4, 0),
  (0, 0, 0),(22, 0, 4),(1, 4, 2),(8, 0, 2),(6, 4, 0),(24, 0, 4),(12, 1, 2),(12, 1, 4),(12, 0, 2),(12, 0, 4),
  (4, 4, 1),(17, 3, 0),(16, 4, 2),(4, 1, 3),(19, 4, 3),(0, 0, 0),(24, 0, 2),(18, 1, 3),(2, 4, 1),(18, 2, 4),
  (20, 0, 2),(24, 1, 3),(11, 4, 3),(12, 2, 3),(8, 0, 1),(21, 3, 2),(2, 4, 2),(23, 3, 0),(8, 1, 3),(6, 0, 3),
  (0, 0, 0),(4, 2, 3),(21, 3, 4),(20, 2, 3),(1, 2, 3),(4, 0, 3),(8, 3, 4),(1, 2, 1),(6, 1, 4),(20, 0, 4),
  (2, 3, 4),(8, 3, 2),(16, 3, 4),(6, 4, 2),(18, 2, 0),(0, 0, 0),(18, 0, 2),(5, 2, 4),(16, 4, 3),(7, 2, 3),
  (2, 4, 3),(19, 4, 0),(6, 4, 1),(1, 3, 0),(8, 4, 3),(3, 3, 0),(1, 3, 2),(19, 3, 2),(21, 4, 3),(3, 3, 2),
  (0, 0, 0),(5, 3, 0),(8, 3, 1),(24, 0, 3),(2, 2, 4),(22, 2, 3),(8, 1, 0),(11, 3, 2),(11, 3, 4),(23, 3, 1),
  (20, 2, 0),(17, 4, 2),(2, 1, 4),(17, 3, 1),(24, 2, 0),(0, 0, 0),(19, 3, 4),(3, 3, 1),(16, 2, 4),(18, 0, 3),
  (4, 1, 4),(11, 4, 0),(12, 2, 0),(11, 4, 1),(12, 2, 1),(23, 4, 0),(6, 0, 4),(7, 2, 0),(1, 2, 4),(21, 4, 0),
  (0, 0, 0),(2, 4, 0),(8, 4, 0),(18, 1, 4),(16, 3, 0),(19, 4, 1),(22, 2, 0),(10, 1, 4),(4, 2, 4),(20, 1, 3),
  (5, 3, 2),(21, 4, 1),(4, 0, 4),(10, 0, 4),(17, 4, 3),(0, 0, 0),(18, 2, 1),(0, 4, 0),(22, 2, 1),(5, 3, 1),
  (16, 3, 1),(14, 2, 3),(16, 1, 4),(4, 4, 3),(20, 2, 1),(0, 4, 1),(24, 2, 1),(10, 2, 4),(18, 1, 0),(12, 1, 3),
  (0, 0, 0),(12, 0, 3),(23, 3, 4),(6, 4, 3),(14, 2, 0),(10, 1, 3),(1, 4, 3),(23, 4, 1),(16, 0, 4),(1, 4, 1),
  (16, 2, 0),(10, 0, 3),(6, 1, 0),(23, 3, 2),(14, 2, 1),(0, 0, 0),(20, 1, 0),(22, 1, 3),(24, 1, 0),(0, 4, 2),
  (13, 4, 3),(5, 2, 0),(8, 0, 3),(20, 0, 3),(16, 3, 2),(10, 2, 3),(16, 2, 1),(17, 3, 2),(2, 3, 1),(22, 0, 3),
  (0, 0, 0),(14, 2, 4),(9, 3, 4),(13, 4, 0),(8, 1, 4),(18, 0, 4),(2, 3, 2),(14, 1, 3),(4, 1, 0),(8, 1, 2),
  (10, 1, 2),(19, 4, 2),(4, 1, 2),(13, 4, 1),(16, 1, 0),(0, 0, 0),(10, 0, 2),(14, 0, 3),(22, 1, 0),(24, 2, 4),
  (14, 1, 0),(6, 1, 2),(2, 2, 1),(21, 4, 2),(10, 1, 0),(7, 2, 4),(4, 2, 0),(1, 2, 0),(12, 1, 0),(11, 4, 2)]]

def base (r i : Nat) := (rows.getD r []).getD i 0
def lookup (p d : Nat) := (inv.getD p []).getD d (0,0,0)
def delta (x y : Nat) := (270 + y - x) % 270
def regular (p d : Nat) : Bool := d % 15 != 0 && (p != 0 || d % 54 != 0)

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem extract {n : Nat} {f : Nat → Bool} (h : every f n = true)
    {i : Nat} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

def forward (r i j : Nat) : Bool :=
  let x := base r i
  let y := base r j
  let d := delta x y
  x < 270 && (i == j || (regular (x%2) d && lookup (x%2) d == (r,i,j)))

def backward (p d : Nat) : Bool :=
  let (r,i,j) := lookup p d
  !regular p d || (r < 25 && i < 5 && j < 5 && i != j &&
    base r i % 2 == p && delta (base r i) (base r j) == d)

theorem certified1 :
    every (fun r => every (fun i => every (forward r i) 5) 5) 25 = true := by decide
theorem certified2 : every (fun p => every (backward p) 270) 2 = true := by decide
#print axioms certified1
#print axioms certified2
theorem bound {r i : Nat} (hr : r < 25) (hi : i < 5) : base r i < 270 := by
  have h := extract (extract (extract certified1 hr) hi) hi
  simp [forward] at h
  exact h

theorem direct {r i j : Nat} (hr : r < 25) (hi : i < 5) (hj : j < 5) (ne : i ≠ j) :
    regular (base r i % 2) (delta (base r i) (base r j)) = true ∧
    lookup (base r i % 2) (delta (base r i) (base r j)) = (r,i,j) := by
  have h := extract (extract (extract certified1 hr) hi) hj
  simp [forward, ne] at h
  exact h.2

theorem reverseKey {p d : Nat} (hp : p < 2) (hd : d < 270) (good : regular p d = true) :
    ∃ r i j, r < 25 ∧ i < 5 ∧ j < 5 ∧ i ≠ j ∧
      base r i % 2 = p ∧ delta (base r i) (base r j) = d := by
  have h := extract (extract certified2 hp) hd
  unfold backward at h
  cases he : lookup p d with
  | mk r ij =>
    cases ij with
    | mk i j =>
      refine ⟨r,i,j,?_⟩
      simp [he, good, and_assoc] at h
      exact h

abbrev Label := Sum (Fin 25 × Fin 135) (Fin 27)
def entry : Label → Fin 5 → Nat
  | .inl (r,t), i => (base r.val i.val + 2*t.val) % 270
  | .inr t, i => 2*t.val + 54*i.val

theorem below (b : Label) (i : Fin 5) : entry b i < 270 := by
  cases b with
  | inl rt => exact Nat.mod_lt _ (by decide)
  | inr t => simp [entry]; omega

theorem shift {a b t : Nat} (ha : a < 270) (hb : b < 270) :
    (a+2*t)%270%2 = a%2 ∧
    delta ((a+2*t)%270) ((b+2*t)%270) = delta a b := by
  unfold delta
  omega

theorem sig {r : Fin 25} {t : Fin 135} {i j : Fin 5} (ne : i ≠ j)
    {x y : Nat} (hx : entry (.inl (r,t)) i = x) (hy : entry (.inl (r,t)) j = y) :
    regular (x%2) (delta x y) = true ∧
    lookup (x%2) (delta x y) = (r.val,i.val,j.val) := by
  subst x; subst y
  have h := shift (bound r.isLt i.isLt) (bound r.isLt j.isLt) (t:=t.val)
  simp only [entry, h.1, h.2]
  exact direct r.isLt i.isLt j.isLt (fun e => ne (Fin.ext e))

theorem different (b : Label) (i j : Fin 5) (ne : i ≠ j) :
    entry b i % 15 ≠ entry b j % 15 := by
  cases b with
  | inr t =>
    simp only [entry]
    omega
  | inl rt =>
    obtain ⟨r,t⟩ := rt
    have h := (sig (r:=r) (t:=t) ne rfl rfl).1
    simp [regular, delta] at h
    omega

def Meets (x y : Nat) (b : Label) :=
  ∃ i j, entry b i = x ∧ entry b j = y

theorem shortKey {t : Fin 27} {x y : Nat} (h : Meets x y (.inr t)) :
    regular (x%2) (delta x y) = false ∧ x % 54 = 2*t.val := by
  obtain ⟨i,j,hx,hy⟩ := h
  simp only [entry] at hx hy
  have he : x % 2 = 0 := by omega
  have hd : delta x y % 54 = 0 := by unfold delta; omega
  simp [regular, he, hd]
  omega

theorem fullKey {r : Fin 25} {t : Fin 135} {x y : Nat} (ne : x ≠ y)
    (h : Meets x y (.inl (r,t))) :
    regular (x%2) (delta x y) = true ∧
    ∃ i j : Fin 5, lookup (x%2) (delta x y) = (r.val,i.val,j.val) ∧
    (base r.val i.val + 2*t.val) % 270 = x := by
  obtain ⟨i,j,hx,hy⟩ := h
  have he : i ≠ j := by intro e; subst j; exact ne (hx.symm.trans hy)
  have g := sig he hx hy
  exact ⟨g.1, i, j, g.2, hx⟩

theorem atMost {x y : Nat} (ne : x ≠ y) (a b : Label)
    (ha : Meets x y a) (hb : Meets x y b) : a = b := by
  rcases a with ⟨r,t⟩|t <;> rcases b with ⟨s,u⟩|u
  · obtain ⟨_,i,j,h,ht⟩ := fullKey ne ha
    obtain ⟨_,k,l,h',hu⟩ := fullKey ne hb
    have e := h.symm.trans h'
    simp only [Prod.mk.injEq] at e
    have rs := Fin.ext e.1
    have ik := Fin.ext e.2.1
    subst s; subst k
    have tu : t = u := by omega
    rw [tu]
  · have h := (fullKey ne ha).1
    rw [(shortKey hb).1] at h
    contradiction
  · have h := (fullKey ne hb).1
    rw [(shortKey ha).1] at h
    contradiction
  · have h := (shortKey ha).2
    have g := (shortKey hb).2
    have tu : t = u := by omega
    rw [tu]

theorem cover {x y : Nat} (hx : x < 270) (hy : y < 270) (ne : x%15 ≠ y%15) :
    ∃ b, Meets x y b := by
  by_cases good : regular (x%2) (delta x y) = true
  · obtain ⟨r,i,j,hr,hi,hj,_,hp,hd⟩ :=
      reverseKey (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) good
    have ha := bound hr hi
    have hb := bound hr hj
    let t := (270 + x - base r i) % 270 / 2
    have ht : t < 135 := by simp only [t]; omega
    refine ⟨.inl (⟨r,hr⟩, ⟨t,ht⟩), ⟨i,hi⟩, ⟨j,hj⟩, ?_, ?_⟩
    · simp only [entry, t]; omega
    · simp only [entry, t]; unfold delta at hd; omega
  · simp [regular, delta] at good
    refine ⟨.inr ⟨x%54/2,by omega⟩, ⟨x/54,by omega⟩, ⟨y/54,by omega⟩, ?_, ?_⟩
    · simp only [entry]; omega
    · simp only [entry]; omega

-- Labels give 25 * 135 + 27 blocks. Each has five positions.
-- Teams are residues modulo 15, each with the 18 points a + 15*k.
theorem teamSize (a : Fin 15) :
    (∀ k : Fin 18, a.val + 15*k.val < 270 ∧ (a.val + 15*k.val)%15 = a.val) ∧
    (∀ x : Fin 270, x.val%15 = a.val →
      ∃ k : Fin 18, x.val = a.val + 15*k.val ∧
      ∀ l : Fin 18, x.val = a.val + 15*l.val → l = k) := by
  constructor
  · intro k; omega
  · intro x h
    refine ⟨⟨x.val/15,by omega⟩, ?_, ?_⟩
    · simp; omega
    · intro l hl; apply Fin.ext; change l.val = x.val / 15; omega

theorem design18 :
    (∀ b i, entry b i < 270) ∧
    (∀ b i j, i ≠ j → entry b i % 15 ≠ entry b j % 15) ∧
    (∀ x y : Fin 270, x.val % 15 ≠ y.val % 15 →
      ∃ b, Meets x.val y.val b ∧ ∀ c, Meets x.val y.val c → c = b) := by
  refine ⟨below, different, ?_⟩
  intro x y ne
  obtain ⟨b,h⟩ := cover x.isLt y.isLt ne
  exact ⟨b,h,fun c hc => atMost (by omega) c b hc h⟩

#print axioms teamSize
#print axioms design18
