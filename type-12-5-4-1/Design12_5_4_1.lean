-- Self-contained Lean 4 kernel-verified proof that an index-one 5-GDD of type 12^5 4^1 exists.
-- No external imports, no sorry, no native_decide.
namespace GDD_12_5_4_1

abbrev Pt := Fin 64

def groupOf (x : Pt) : Nat :=
  if x.val < 60 then x.val / 12 else 5

def Nodup {α : Type} : List α → Prop
  | [] => True
  | a :: t => a ∉ t ∧ Nodup t

def isNodup {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: t => !decide (a ∈ t) && isNodup t

theorem nodup_of_isNodup {α : Type} [DecidableEq α] (l : List α) (h : isNodup l = true) :
    Nodup l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [isNodup, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact ⟨h.1, ih h.2⟩

def finRangeAux (n : Nat) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => ⟨k, hk⟩ :: finRangeAux n k (Nat.le_of_lt hk)

def finRange (n : Nat) : List (Fin n) := finRangeAux n n (Nat.le_refl n)

def Is5GDD_12_5_4_1 (B : List (List Pt)) : Prop :=
  B.length = 168 ∧
  Nodup B ∧
  (∀ b ∈ B, b.length = 5 ∧ Nodup b) ∧
  (∀ x y : Pt, x ≠ y →
    (B.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      if groupOf x = groupOf y then 0 else 1)

theorem group_sizes :
    (∀ g : Nat, g < 5 → ((finRange 64).filter (fun x => groupOf x == g)).length = 12) ∧
    ((finRange 64).filter (fun x => groupOf x == 5)).length = 4 := by
  constructor
  · intro g hg
    by_cases h0 : g = 0; · subst g; decide
    by_cases h1 : g = 1; · subst g; decide
    by_cases h2 : g = 2; · subst g; decide
    by_cases h3 : g = 3; · subst g; decide
    by_cases h4 : g = 4; · subst g; decide
    omega
  · decide

-- Elementary list helpers and O(N log N) pure-kernel merge sort preserving multiplicities

def bindL {α β : Type} : List α → (α → List β) → List β
  | [], _ => []
  | a :: t, f => f a ++ bindL t f

theorem mem_bindL {α β : Type} {l : List α} {f : α → List β} {y : β} :
    y ∈ bindL l f ↔ ∃ a ∈ l, y ∈ f a := by
  induction l with
  | nil => simp [bindL]
  | cons x xs ih =>
    simp only [bindL, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨a, ha, hy⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨a, Or.inr ha, hy⟩
    · rintro ⟨a, rfl | ha, hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨a, ha, hy⟩

theorem nodup_append {α : Type} {u v : List α} (hu : Nodup u) (hv : Nodup v)
    (hdisj : ∀ x ∈ u, x ∉ v) : Nodup (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons a t ih =>
    rcases hu with ⟨hat, hnt⟩
    refine ⟨?_, ih hnt (fun x hx => hdisj x (List.Mem.tail a hx))⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hat h1
    · exact hdisj a (List.Mem.head t) h2

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : Nodup l) : Nodup (l.map f) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    rcases hnd with ⟨hat, hnt⟩
    refine ⟨?_, ih hnt⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
    exact hat (hinj b a hfab ▸ hb)

theorem mem_map_iff_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} {a : α} : f a ∈ l.map f ↔ a ∈ l := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨x, hx, hfx⟩
    rw [← hinj x a hfx]
    exact hx
  · intro h
    exact List.mem_map.mpr ⟨a, h, rfl⟩

theorem nodup_product {α β : Type} (u : List α) (v : List β) (hu : Nodup u) (hv : Nodup v) :
    Nodup (bindL u (fun p => v.map (fun q => (p, q)))) := by
  induction u with
  | nil => trivial
  | cons x xs ih =>
    rcases hu with ⟨hxxs, hndxs⟩
    simp only [bindL]
    apply nodup_append
    · exact nodup_map_of_inj (fun a b h => (Prod.mk.inj h).2) hv
    · exact ih hndxs
    · intro p1 hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨q1, _, rfl⟩
      rcases mem_bindL.mp hp2 with ⟨x2, hx2, hq2⟩
      rcases List.mem_map.mp hq2 with ⟨q2, _, heq⟩
      have hxx : x2 = x := (Prod.mk.inj heq).1
      exact hxxs (hxx ▸ hx2)

def orderedPairs {γ : Type} (b : List γ) : List (γ × γ) :=
  bindL b (fun p => b.map (fun q => (p, q)))

theorem nodup_orderedPairs {γ : Type} {b : List γ} (hnd : Nodup b) :
    Nodup (orderedPairs b) :=
  nodup_product b b hnd hnd

theorem mem_orderedPairs {γ : Type} {b : List γ} {p q : γ} :
    (p, q) ∈ orderedPairs b ↔ p ∈ b ∧ q ∈ b := by
  unfold orderedPairs
  constructor
  · intro h
    rcases mem_bindL.mp h with ⟨x, hx, hq⟩
    rcases List.mem_map.mp hq with ⟨y, hy, heq⟩
    cases heq
    exact ⟨hx, hy⟩
  · rintro ⟨hp, hq⟩
    exact mem_bindL.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩

theorem nodup_filter {γ : Type} (l : List γ) (r : γ → Bool) (hnd : Nodup l) :
    Nodup (l.filter r) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    rcases hnd with ⟨hat, hnt⟩
    simp only [List.filter]
    cases r a with
    | false => exact ih hnt
    | true => exact ⟨fun hm => hat (List.mem_filter.mp hm).1, ih hnt⟩

def countNat (l : List Nat) (k : Nat) : Nat := (l.filter (· == k)).length

theorem countNat_nil (k : Nat) : countNat [] k = 0 := rfl

theorem countNat_cons (a : Nat) (l : List Nat) (k : Nat) :
    countNat (a :: l) k = (if a == k then 1 else 0) + countNat l k := by
  unfold countNat
  simp only [List.filter]
  cases a == k <;> simp <;> omega

theorem countNat_append (u v : List Nat) (k : Nat) :
    countNat (u ++ v) k = countNat u k + countNat v k := by
  unfold countNat
  rw [List.filter_append, List.length_append]

def splitList : List Nat → List Nat × List Nat
  | [] => ([], [])
  | a :: t =>
    let p := splitList t
    (a :: p.2, p.1)

theorem countNat_splitList (l : List Nat) (k : Nat) :
    countNat l k = countNat (splitList l).1 k + countNat (splitList l).2 k := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [splitList, countNat_cons]
    omega

def mergeFuel : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeFuel f xs (y :: ys) else y :: mergeFuel f (x :: xs) ys

def mergeNat (xs ys : List Nat) : List Nat :=
  mergeFuel (xs.length + ys.length) xs ys

theorem countNat_mergeFuel (f : Nat) (xs ys : List Nat) (k : Nat) :
    countNat (mergeFuel f xs ys) k = countNat xs k + countNat ys k := by
  induction f generalizing xs ys with
  | zero => exact countNat_append xs ys k
  | succ f' ih =>
    cases xs with
    | nil => simp [mergeFuel, countNat_nil]
    | cons x xs' =>
      cases ys with
      | nil => simp [mergeFuel, countNat_nil]
      | cons y ys' =>
        simp only [mergeFuel]
        split
        · rw [countNat_cons, ih xs' (y :: ys'), countNat_cons x xs' k]
          omega
        · rw [countNat_cons, ih (x :: xs') ys', countNat_cons y ys' k]
          omega

theorem countNat_mergeNat (xs ys : List Nat) (k : Nat) :
    countNat (mergeNat xs ys) k = countNat xs k + countNat ys k :=
  countNat_mergeFuel _ xs ys k

def msortFuel : Nat → List Nat → List Nat
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | f + 1, l =>
    let p := splitList l
    mergeNat (msortFuel f p.1) (msortFuel f p.2)

theorem countNat_msortFuel (f : Nat) (l : List Nat) (k : Nat) :
    countNat (msortFuel f l) k = countNat l k := by
  induction f generalizing l with
  | zero => rfl
  | succ f' ih =>
    match l with
    | [] => rfl
    | [a] => rfl
    | a :: b :: t =>
      simp only [msortFuel]
      rw [countNat_mergeNat, ih, ih]
      exact (countNat_splitList (a :: b :: t) k).symm

theorem countNat_of_nodup {l : List Nat} (hnd : Nodup l) (k : Nat) :
    countNat l k = if k ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [countNat]
  | cons a t ih =>
    rcases hnd with ⟨hat, hnt⟩
    rw [countNat_cons, ih hnt]
    by_cases hka : k = a
    · subst hka
      simp [hat]
    · have hbeq : (a == k) = false := by
        cases h : (a == k) with
        | false => rfl
        | true =>
          have heq : a = k := by simpa using h
          exact absurd heq.symm hka
      simp [hbeq, hka]

def ascRangeAux (start : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => start :: ascRangeAux (start + 1) len

theorem mem_ascRangeAux (start len x : Nat) :
    x ∈ ascRangeAux start len ↔ start ≤ x ∧ x < start + len := by
  induction len generalizing start with
  | zero => simp [ascRangeAux]
  | succ k ih =>
    simp only [ascRangeAux, List.mem_cons, ih (start + 1)]
    omega

theorem nodup_ascRangeAux (start len : Nat) : Nodup (ascRangeAux start len) := by
  induction len generalizing start with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_, ih (start + 1)⟩
    intro hm
    have := (mem_ascRangeAux (start + 1) k start).mp hm
    omega

-- Pair encoding on Fin 64 × Fin 64 into 0..4095, partitioned into 8 buckets of 512

def code (p : Pt × Pt) : Nat := 64 * p.1.val + p.2.val

theorem code_inj (a b : Pt × Pt) : code a = code b → a = b := by
  intro h
  unfold code at h
  apply Prod.ext <;> apply Fin.ext <;> omega

def groupNat (n : Nat) : Nat := if n < 60 then n / 12 else 5

def row (b : List Pt) : List Nat :=
  ((orderedPairs b).filter (fun p => decide (p.1 ≠ p.2))).map code

def goal : List Nat :=
  (ascRangeAux 0 4096).filter (fun k => groupNat (k / 64) != groupNat (k % 64))

theorem tally (b : List Pt) (h : Nodup b) (x y : Pt) (ne : x ≠ y) :
    countNat (row b) (code (x, y)) = if x ∈ b ∧ y ∈ b then 1 else 0 := by
  have H : Nodup (row b) :=
    nodup_map_of_inj code_inj (nodup_filter _ _ (nodup_orderedPairs h))
  rw [countNat_of_nodup H]
  unfold row
  simp only [mem_map_iff_of_inj code_inj, List.mem_filter, mem_orderedPairs, decide_eq_true_eq, ne, and_true]
  simp [ne]

theorem tallyAll (B : List (List Pt)) (h : ∀ b ∈ B, b.length = 5 ∧ Nodup b)
    (x y : Pt) (ne : x ≠ y) :
    (B.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      countNat (bindL B row) (code (x, y)) := by
  induction B with
  | nil => rfl
  | cons b l ih =>
    rw [bindL, countNat_append, tally b (h b (by simp)).2 x y ne,
      ← ih (fun c hc => h c (by simp [hc]))]
    by_cases hx : x ∈ b <;> by_cases hy : y ∈ b <;> simp [List.filter, hx, hy, Nat.add_comm]

def bucket (r : Nat) (l : List Nat) : List Nat := l.filter (fun k => k / 512 == r)

theorem countNat_bucket (l : List Nat) (k : Nat) :
    countNat (bucket (k / 512) l) k = countNat l k := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases e : a = k
    · subst a
      simp [bucket, List.filter, countNat_cons] at ih ⊢
      rw [ih]
    · cases h : (a / 512 == k / 512) <;>
        simp [bucket, List.filter, h, countNat_cons, e] at ih ⊢ <;> exact ih

def matchesAt (B : List (List Pt)) (r : Nat) : Bool :=
  msortFuel 10 (bucket r (bindL B row)) == bucket r goal

theorem certify (B : List (List Pt))
    (hlen : B.length = 168)
    (hndB : isNodup B = true)
    (hshape : B.all (fun b => b.length == 5 && isNodup b) = true)
    (hsort : ∀ r : Nat, r < 8 → matchesAt B r = true) :
    Is5GDD_12_5_4_1 B := by
  have hb : ∀ b ∈ B, b.length = 5 ∧ Nodup b := by
    intro b hx
    have hh := List.all_eq_true.mp hshape b hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact ⟨hh.1, nodup_of_isNodup b hh.2⟩
  refine ⟨hlen, nodup_of_isNodup B hndB, hb, ?_⟩
  intro x y ne
  have hr : code (x, y) / 512 < 8 := by unfold code; omega
  have hs := (beq_iff_eq _ _).mp
    (show (msortFuel 10 (bucket (code (x, y) / 512) (bindL B row)) ==
           bucket (code (x, y) / 512) goal) = true from hsort _ hr)
  have hg : Nodup goal := nodup_filter _ _ (nodup_ascRangeAux 0 4096)
  rw [tallyAll B hb x y ne, ← countNat_bucket, ← countNat_msortFuel 10, hs,
      countNat_bucket, countNat_of_nodup hg]
  have hm : code (x, y) ∈ goal ↔ groupOf x ≠ groupOf y := by
    simp only [goal, List.mem_filter, mem_ascRangeAux, bne_iff_ne, code]
    have hq : (64 * x.val + y.val) / 64 = x.val := by omega
    have hrem : (64 * x.val + y.val) % 64 = y.val := by omega
    rw [hq, hrem]
    have hgx : groupNat x.val = groupOf x := rfl
    have hgy : groupNat y.val = groupOf y := rfl
    rw [hgx, hgy]
    omega
  by_cases e : groupOf x = groupOf y <;> simp [hm, e]

-- The 168 explicit 5-blocks (exact match to blocks_12_5_4_1.txt)
def blocks : List (List Pt) := [
  [0, 12, 33, 39, 56],
  [0, 13, 29, 45, 59],
  [0, 14, 32, 43, 54],
  [0, 15, 28, 38, 48],
  [0, 16, 26, 47, 53],
  [0, 17, 34, 42, 55],
  [0, 18, 36, 57, 61],
  [0, 19, 27, 40, 63],
  [0, 20, 31, 46, 50],
  [0, 21, 35, 37, 52],
  [0, 22, 25, 44, 51],
  [0, 23, 30, 58, 62],
  [0, 24, 41, 49, 60],
  [1, 12, 31, 59, 61],
  [1, 13, 34, 40, 57],
  [1, 14, 30, 46, 48],
  [1, 15, 33, 44, 55],
  [1, 16, 29, 39, 49],
  [1, 17, 27, 36, 54],
  [1, 18, 35, 43, 56],
  [1, 19, 37, 58, 60],
  [1, 20, 28, 41, 63],
  [1, 21, 32, 47, 51],
  [1, 22, 24, 38, 53],
  [1, 23, 26, 45, 52],
  [1, 25, 42, 50, 62],
  [2, 12, 27, 46, 53],
  [2, 13, 32, 48, 60],
  [2, 14, 35, 41, 58],
  [2, 15, 31, 47, 49],
  [2, 16, 34, 45, 56],
  [2, 17, 30, 40, 50],
  [2, 18, 28, 37, 55],
  [2, 19, 24, 44, 57],
  [2, 20, 38, 59, 62],
  [2, 21, 29, 42, 61],
  [2, 22, 33, 36, 52],
  [2, 23, 25, 39, 54],
  [2, 26, 43, 51, 63],
  [3, 12, 26, 40, 55],
  [3, 13, 28, 47, 54],
  [3, 14, 33, 49, 61],
  [3, 15, 24, 42, 59],
  [3, 16, 32, 36, 50],
  [3, 17, 35, 46, 57],
  [3, 18, 31, 41, 51],
  [3, 19, 29, 38, 56],
  [3, 20, 25, 45, 58],
  [3, 21, 39, 48, 63],
  [3, 22, 30, 43, 60],
  [3, 23, 34, 37, 53],
  [3, 27, 44, 52, 62],
  [4, 12, 35, 38, 54],
  [4, 13, 27, 41, 56],
  [4, 14, 29, 36, 55],
  [4, 15, 34, 50, 63],
  [4, 16, 25, 43, 48],
  [4, 17, 33, 37, 51],
  [4, 18, 24, 47, 58],
  [4, 19, 32, 42, 52],
  [4, 20, 30, 39, 57],
  [4, 21, 26, 46, 59],
  [4, 22, 40, 49, 62],
  [4, 23, 31, 44, 60],
  [4, 28, 45, 53, 61],
  [5, 12, 32, 45, 63],
  [5, 13, 24, 39, 55],
  [5, 14, 28, 42, 57],
  [5, 15, 30, 37, 56],
  [5, 16, 35, 51, 62],
  [5, 17, 26, 44, 49],
  [5, 18, 34, 38, 52],
  [5, 19, 25, 36, 59],
  [5, 20, 33, 43, 53],
  [5, 21, 31, 40, 58],
  [5, 22, 27, 47, 48],
  [5, 23, 41, 50, 61],
  [5, 29, 46, 54, 60],
  [6, 12, 42, 51, 60],
  [6, 13, 33, 46, 62],
  [6, 14, 25, 40, 56],
  [6, 15, 29, 43, 58],
  [6, 16, 31, 38, 57],
  [6, 17, 24, 52, 63],
  [6, 18, 27, 45, 50],
  [6, 19, 35, 39, 53],
  [6, 20, 26, 37, 48],
  [6, 21, 34, 44, 54],
  [6, 22, 32, 41, 59],
  [6, 23, 28, 36, 49],
  [6, 30, 47, 55, 61],
  [7, 12, 29, 37, 50],
  [7, 13, 43, 52, 61],
  [7, 14, 34, 47, 62],
  [7, 15, 26, 41, 57],
  [7, 16, 30, 44, 59],
  [7, 17, 32, 39, 58],
  [7, 18, 25, 53, 60],
  [7, 19, 28, 46, 51],
  [7, 20, 24, 40, 54],
  [7, 21, 27, 38, 49],
  [7, 22, 35, 45, 55],
  [7, 23, 33, 42, 48],
  [7, 31, 36, 56, 63],
  [8, 12, 34, 43, 49],
  [8, 13, 30, 38, 51],
  [8, 14, 44, 53, 63],
  [8, 15, 35, 36, 60],
  [8, 16, 27, 42, 58],
  [8, 17, 31, 45, 48],
  [8, 18, 33, 40, 59],
  [8, 19, 26, 54, 61],
  [8, 20, 29, 47, 52],
  [8, 21, 25, 41, 55],
  [8, 22, 28, 39, 50],
  [8, 23, 24, 46, 56],
  [8, 32, 37, 57, 62],
  [9, 12, 25, 47, 57],
  [9, 13, 35, 44, 50],
  [9, 14, 31, 39, 52],
  [9, 15, 45, 54, 62],
  [9, 16, 24, 37, 61],
  [9, 17, 28, 43, 59],
  [9, 18, 32, 46, 49],
  [9, 19, 34, 41, 48],
  [9, 20, 27, 55, 60],
  [9, 21, 30, 36, 53],
  [9, 22, 26, 42, 56],
  [9, 23, 29, 40, 51],
  [9, 33, 38, 58, 63],
  [10, 12, 30, 41, 52],
  [10, 13, 26, 36, 58],
  [10, 14, 24, 45, 51],
  [10, 15, 32, 40, 53],
  [10, 16, 46, 55, 63],
  [10, 17, 25, 38, 61],
  [10, 18, 29, 44, 48],
  [10, 19, 33, 47, 50],
  [10, 20, 35, 42, 49],
  [10, 21, 28, 56, 62],
  [10, 22, 31, 37, 54],
  [10, 23, 27, 43, 57],
  [10, 34, 39, 59, 60],
  [11, 12, 28, 44, 58],
  [11, 13, 31, 42, 53],
  [11, 14, 27, 37, 59],
  [11, 15, 25, 46, 52],
  [11, 16, 33, 41, 54],
  [11, 17, 47, 56, 60],
  [11, 18, 26, 39, 62],
  [11, 19, 30, 45, 49],
  [11, 20, 34, 36, 51],
  [11, 21, 24, 43, 50],
  [11, 22, 29, 57, 63],
  [11, 23, 32, 38, 55],
  [11, 35, 40, 48, 61],
  [12, 24, 36, 48, 62],
  [13, 25, 37, 49, 63],
  [14, 26, 38, 50, 60],
  [15, 27, 39, 51, 61],
  [16, 28, 40, 52, 60],
  [17, 29, 41, 53, 62],
  [18, 30, 42, 54, 63],
  [19, 31, 43, 55, 62],
  [20, 32, 44, 56, 61],
  [21, 33, 45, 57, 60],
  [22, 34, 46, 58, 61],
  [23, 35, 47, 59, 63]
]

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem bucket0 : matchesAt blocks 0 = true := by decide
theorem bucket1 : matchesAt blocks 1 = true := by decide
theorem bucket2 : matchesAt blocks 2 = true := by decide
theorem bucket3 : matchesAt blocks 3 = true := by decide
theorem bucket4 : matchesAt blocks 4 = true := by decide
theorem bucket5 : matchesAt blocks 5 = true := by decide
theorem bucket6 : matchesAt blocks 6 = true := by decide
theorem bucket7 : matchesAt blocks 7 = true := by decide

theorem verified : Is5GDD_12_5_4_1 blocks := by
  apply certify blocks (by decide) (by decide) (by decide)
  intro r hr
  by_cases e : r = 0; · subst r; exact bucket0
  by_cases e : r = 1; · subst r; exact bucket1
  by_cases e : r = 2; · subst r; exact bucket2
  by_cases e : r = 3; · subst r; exact bucket3
  by_cases e : r = 4; · subst r; exact bucket4
  by_cases e : r = 5; · subst r; exact bucket5
  by_cases e : r = 6; · subst r; exact bucket6
  by_cases e : r = 7; · subst r; exact bucket7
  omega

theorem exists_5gdd_12_5_4_1 : ∃ B : List (List Pt), Is5GDD_12_5_4_1 B :=
  ⟨blocks, verified⟩

#print axioms exists_5gdd_12_5_4_1
#print axioms group_sizes

end GDD_12_5_4_1
