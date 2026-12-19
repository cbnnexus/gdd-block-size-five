/-
  GeminiVerify.lean — Independent, pure-kernel Lean 4.9.0 verification
  of index-1 5-GDDs of types 14^11, 18^11 and 58^11.

  ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO external imports.
-/

namespace GeminiVerify

-- ============================================================================
-- 1. Core Definition of an Index-1 5-GDD of type g^11
-- ============================================================================

def Nodup {α : Type} : List α → Prop
  | [] => True
  | a :: t => a ∉ t ∧ Nodup t

def Is5GDD (g : Nat) (B : List (List (Fin (11 * g)))) : Prop :=
  B.length = 11 * g * g / 2 ∧
  (∀ b ∈ B, b.length = 5 ∧ Nodup b) ∧
  (∀ x y : Fin (11 * g), x ≠ y →
    (B.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      if x.val % 11 = y.val % 11 then 0 else 1)

-- ============================================================================
-- 2. Elementary List Lemmas & O(N log N) Pure-Kernel Multiset Equality
-- ============================================================================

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

theorem filter_bindL {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (bindL l f).filter p = bindL l (fun a => (f a).filter p) := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [bindL, List.filter_append, ih]

theorem length_bindL {α β : Type} (l : List α) (f : α → List β) :
    (bindL l f).length = (l.map (fun a => (f a).length)).foldr (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [bindL, List.length_append, List.map, List.foldr, ih]

theorem foldr_add_eq_sum {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a = g a) :
    (l.map f).foldr (· + ·) 0 = (l.map g).foldr (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map, List.foldr]
    rw [h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx))]

theorem foldr_add_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).foldr (· + ·) 0 = l.length * c := by
  induction l with
  | nil => simp
  | cons h t ih =>
    simp only [List.map, List.foldr, List.length, ih]
    rw [Nat.succ_mul, Nat.add_comm]

theorem filter_length_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map, List.filter]
    cases p (f h) <;> simp [ih]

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

theorem filter_length_bijection {α β : Type}
    (l1 : List α) (l2 : List β) (p : α → Bool) (q : β → Bool)
    (h1 : Nodup l1) (h2 : Nodup l2)
    (φ : α → β) (ψ : β → α)
    (hφ_mem : ∀ a ∈ l1, p a = true → φ a ∈ l2 ∧ q (φ a) = true)
    (hψ_mem : ∀ b ∈ l2, q b = true → ψ b ∈ l1 ∧ p (ψ b) = true)
    (hψφ : ∀ a ∈ l1, p a = true → ψ (φ a) = a)
    (hφψ : ∀ b ∈ l2, q b = true → φ (ψ b) = b) :
    (l1.filter p).length = (l2.filter q).length := by
  have le_of_inj : ∀ {γ δ : Type} (u : List γ) (v : List δ) (f : γ → δ),
      Nodup u → (∀ x ∈ u, f x ∈ v) → (∀ x ∈ u, ∀ y ∈ u, f x = f y → x = y) →
      u.length ≤ v.length := by
    intro γ δ u
    induction u with
    | nil => intros; exact Nat.zero_le _
    | cons x xs ih =>
      intro v f hnd hsub hinj
      rcases hnd with ⟨hx_not_xs, hnd_xs⟩
      have hfx : f x ∈ v := hsub x (List.Mem.head xs)
      have split_mem : ∀ {τ : Type} (w : List τ) (z : τ), z ∈ w →
          ∃ w1 w2, w = w1 ++ z :: w2 := by
        intro τ w z hz
        induction w with
        | nil => cases hz
        | cons a t iht =>
          cases hz with
          | head _ => exact ⟨[], t, rfl⟩
          | tail _ ht =>
            rcases iht ht with ⟨w1, w2, rfl⟩
            exact ⟨a :: w1, w2, rfl⟩
      rcases split_mem v (f x) hfx with ⟨v1, v2, hv⟩
      have hsub_xs : ∀ y ∈ xs, f y ∈ v1 ++ v2 := by
        intro y hy
        have hfy : f y ∈ v1 ++ f x :: v2 := hv ▸ hsub y (List.Mem.tail x hy)
        rcases List.mem_append.mp hfy with h | h
        · exact List.mem_append.mpr (Or.inl h)
        · rcases List.mem_cons.mp h with hEq | h2'
          · have hyx : y = x := hinj y (List.Mem.tail x hy) x (List.Mem.head xs) hEq
            exact absurd (hyx ▸ hy) hx_not_xs
          · exact List.mem_append.mpr (Or.inr h2')
      have hle := ih (v1 ++ v2) f hnd_xs hsub_xs (fun a ha b hb =>
        hinj a (List.Mem.tail x ha) b (List.Mem.tail x hb))
      have hvlen : v.length = v1.length + (v2.length + 1) := by
        rw [hv, List.length_append, List.length_cons]
      have happlen : (v1 ++ v2).length = v1.length + v2.length := List.length_append v1 v2
      rw [List.length_cons]
      omega
  have hle1 : (l1.filter p).length ≤ (l2.filter q).length := by
    apply le_of_inj _ _ φ (nodup_filter l1 p h1)
    · intro a ha
      rcases List.mem_filter.mp ha with ⟨ha1, hpa⟩
      have ⟨hm, hq⟩ := hφ_mem a ha1 hpa
      exact List.mem_filter.mpr ⟨hm, hq⟩
    · intro a ha b hb hfab
      rcases List.mem_filter.mp ha with ⟨ha1, hpa⟩
      rcases List.mem_filter.mp hb with ⟨hb1, hpb⟩
      have h1' := hψφ a ha1 hpa
      have h2' := hψφ b hb1 hpb
      rw [← h1', ← h2', hfab]
  have hle2 : (l2.filter q).length ≤ (l1.filter p).length := by
    apply le_of_inj _ _ ψ (nodup_filter l2 q h2)
    · intro b hb
      rcases List.mem_filter.mp hb with ⟨hb2, hqb⟩
      have ⟨hm, hp⟩ := hψ_mem b hb2 hqb
      exact List.mem_filter.mpr ⟨hm, hp⟩
    · intro a ha b hb hfab
      rcases List.mem_filter.mp ha with ⟨ha2, hqa⟩
      rcases List.mem_filter.mp hb with ⟨hb2, hqb⟩
      have h1' := hφψ a ha2 hqa
      have h2' := hφψ b hb2 hqb
      rw [← h1', ← h2', hfab]
  omega

-- O(N log N) kernel merge sort preserving exact Nat multiplicities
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

/-- If `l` is a nodup list of `Nat`s, `countNat l k` is 1 iff `k ∈ l`, else 0. -/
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

def finRangeAux (n : Nat) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => ⟨k, hk⟩ :: finRangeAux n k (Nat.le_of_lt hk)

def finRange (n : Nat) : List (Fin n) := finRangeAux n n (Nat.le_refl n)

theorem length_finRangeAux (n k : Nat) (hk : k ≤ n) : (finRangeAux n k hk).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [finRangeAux, ih (Nat.le_of_lt hk)]

theorem length_finRange (n : Nat) : (finRange n).length = n :=
  length_finRangeAux n n (Nat.le_refl n)

theorem mem_finRangeAux (n k : Nat) (hk : k ≤ n) (x : Fin n) (hx : x.val < k) :
    x ∈ finRangeAux n k hk := by
  induction k with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ m ih =>
    unfold finRangeAux
    by_cases heq : x.val = m
    · have : x = ⟨m, hk⟩ := Fin.ext heq
      rw [this]
      exact List.Mem.head _
    · apply List.Mem.tail
      exact ih (Nat.le_of_lt hk) (by omega)

theorem mem_finRange (n : Nat) (x : Fin n) : x ∈ finRange n :=
  mem_finRangeAux n n (Nat.le_refl n) x x.isLt

theorem mem_finRangeAux_lt (n k : Nat) (hk : k ≤ n) (x : Fin n) (hm : x ∈ finRangeAux n k hk) :
    x.val < k := by
  induction k with
  | zero => cases hm
  | succ m ih =>
    unfold finRangeAux at hm
    cases hm with
    | head _ => exact Nat.lt_succ_self m
    | tail _ ht => exact Nat.lt_succ_of_lt (ih (Nat.le_of_lt hk) ht)

theorem nodup_finRangeAux (n k : Nat) (hk : k ≤ n) : Nodup (finRangeAux n k hk) := by
  induction k with
  | zero => trivial
  | succ m ih =>
    unfold finRangeAux
    refine ⟨?_, ih (Nat.le_of_lt hk)⟩
    intro hm
    exact Nat.lt_irrefl m (mem_finRangeAux_lt n m (Nat.le_of_lt hk) ⟨m, hk⟩ hm)

theorem nodup_finRange (n : Nat) : Nodup (finRange n) :=
  nodup_finRangeAux n n (Nat.le_refl n)

-- Ascending `range` 0..n-1 with Nodup and Mem proofs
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

-- ============================================================================
-- 3. General Cyclic Shift / Difference Theorem on `α × Fin n`
-- ============================================================================

def addMod (n : Nat) (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def subMod (n : Nat) (a b : Fin n) : Fin n :=
  ⟨(a.val + n - b.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

theorem mod_eq_sub_of_ge (n x : Nat) (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  have hx : x = (x - n) + n := by omega
  conv => lhs; rw [hx]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem addMod_subMod_eq (n : Nat) (a b : Fin n) : addMod n a (subMod n b a) = b := by
  apply Fin.ext
  show (a.val + (b.val + n - a.val) % n) % n = b.val
  have ha := a.isLt; have hb := b.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : a.val + (b.val + n - a.val) = b.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem subMod_eq_of_addMod_eq (n : Nat) (a t b : Fin n) (h : addMod n a t = b) :
    t = subMod n b a := by
  apply Fin.ext
  have hval : (a.val + t.val) % n = b.val := congrArg Fin.val h
  show t.val = (b.val + n - a.val) % n
  have ha := a.isLt; have ht := t.isLt; have hb := b.isLt
  by_cases hlt : a.val + t.val < n
  · rw [Nat.mod_eq_of_lt hlt] at hval
    have h2 : b.val + n - a.val = t.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · rw [mod_eq_sub_of_ge n (a.val + t.val) (by omega) (by omega)] at hval
    have h2 : b.val + n - a.val = t.val := by omega
    rw [h2, Nat.mod_eq_of_lt ht]

theorem addMod_cancel_left (n : Nat) (a b t : Fin n) (h : addMod n a t = addMod n b t) :
    a = b := by
  have h2 : (a.val + t.val) % n = (b.val + t.val) % n := congrArg Fin.val h
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt; have ht := t.isLt
  by_cases ha1 : a.val + t.val < n <;> by_cases hb1 : b.val + t.val < n
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h2; omega
  · rw [Nat.mod_eq_of_lt ha1, mod_eq_sub_of_ge n _ (by omega) (by omega)] at h2; omega
  · rw [mod_eq_sub_of_ge n _ (by omega) (by omega), Nat.mod_eq_of_lt hb1] at h2; omega
  · rw [mod_eq_sub_of_ge n _ (by omega) (by omega), mod_eq_sub_of_ge n _ (by omega) (by omega)] at h2; omega

theorem subMod_addMod_eq (n : Nat) (a b t : Fin n) :
    subMod n (addMod n b t) (addMod n a t) = subMod n b a := by
  have h1 : addMod n (addMod n a t) (subMod n b a) = addMod n b t := by
    apply Fin.ext
    show ((a.val + t.val) % n + (b.val + n - a.val) % n) % n = (b.val + t.val) % n
    have ha := a.isLt
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have hrew : (a.val + t.val) + (b.val + n - a.val) = (b.val + t.val) + n := by omega
    rw [hrew, Nat.add_mod_right]
  exact (subMod_eq_of_addMod_eq n (addMod n a t) (subMod n b a) (addMod n b t) h1).symm

theorem subMod_eq_zero_iff (n : Nat) (a b : Fin n) : (subMod n a b).val = 0 ↔ a = b := by
  have ha := a.isLt; have hb := b.isLt
  constructor
  · intro h
    apply Fin.ext
    have hmod : (a.val + n - b.val) % n = 0 := h
    by_cases hlt : a.val < b.val
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · have : a.val + n - b.val = (a.val - b.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  · rintro rfl
    show (a.val + n - a.val) % n = 0
    have : a.val + n - a.val = n := by omega
    rw [this, Nat.mod_self]

def shiftPt {α : Type} (n : Nat) (t : Fin n) (p : α × Fin n) : α × Fin n :=
  (p.1, addMod n p.2 t)

theorem shiftPt_inj {α : Type} (n : Nat) (t : Fin n) (p q : α × Fin n)
    (h : shiftPt n t p = shiftPt n t q) : p = q := by
  cases p; cases q
  simp only [shiftPt, Prod.mk.injEq] at h
  exact Prod.ext h.1 (addMod_cancel_left n _ _ t h.2)

theorem shift_block_pair_count {α : Type} [DecidableEq α] (n : Nat)
    (b : List (α × Fin n)) (hnd : Nodup b) (x y : α × Fin n) :
    (((finRange n).map (fun t => b.map (shiftPt n t))).filter
      (fun blk => decide (x ∈ blk) && decide (y ∈ blk))).length =
    ((orderedPairs b).filter
      (fun pq => decide (pq.1.1 = x.1) && decide (pq.2.1 = y.1) &&
                 decide (subMod n pq.2.2 pq.1.2 = subMod n y.2 x.2))).length := by
  rw [filter_length_map]
  let φ : Fin n → (α × Fin n) × (α × Fin n) := fun t => ((x.1, subMod n x.2 t), (y.1, subMod n y.2 t))
  let ψ : (α × Fin n) × (α × Fin n) → Fin n := fun pq => subMod n x.2 pq.1.2
  apply filter_length_bijection (finRange n) (orderedPairs b) _ _
    (nodup_finRange n) (nodup_orderedPairs hnd) φ ψ
  · intro t _ ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨hx, hy⟩
    rcases List.mem_map.mp hx with ⟨p, hp, hpx⟩
    rcases List.mem_map.mp hy with ⟨q, hq, hqy⟩
    have hp1 : p.1 = x.1 := by simpa [shiftPt] using congrArg Prod.fst hpx
    have hq1 : q.1 = y.1 := by simpa [shiftPt] using congrArg Prod.fst hqy
    have hpx2 : addMod n p.2 t = x.2 := by simpa [shiftPt] using congrArg Prod.snd hpx
    have hqy2 : addMod n q.2 t = y.2 := by simpa [shiftPt] using congrArg Prod.snd hqy
    have hp2 : p.2 = subMod n x.2 t := by
      have h' : addMod n t p.2 = x.2 := by
        apply Fin.ext
        simpa [addMod, Nat.add_comm] using congrArg Fin.val hpx2
      exact subMod_eq_of_addMod_eq n t p.2 x.2 h'
    have hq2 : q.2 = subMod n y.2 t := by
      have h' : addMod n t q.2 = y.2 := by
        apply Fin.ext
        simpa [addMod, Nat.add_comm] using congrArg Fin.val hqy2
      exact subMod_eq_of_addMod_eq n t q.2 y.2 h'
    have hφeq : φ t = (p, q) := Prod.ext (Prod.ext hp1.symm hp2.symm) (Prod.ext hq1.symm hq2.symm)
    rw [hφeq]
    refine ⟨mem_orderedPairs.mpr ⟨hp, hq⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hp1, hq1⟩, ?_⟩
    rw [← hpx2, ← hqy2, subMod_addMod_eq]
  · intro pq hpq hcond
    refine ⟨mem_finRange n (ψ pq), ?_⟩
    rcases mem_orderedPairs.mp hpq with ⟨hp, hq⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
    rcases hcond with ⟨⟨hp1, hq1⟩, hdiff⟩
    constructor
    · refine List.mem_map.mpr ⟨pq.1, hp, Prod.ext hp1 (addMod_subMod_eq n pq.1.2 x.2)⟩
    · refine List.mem_map.mpr ⟨pq.2, hq, Prod.ext hq1 ?_⟩
      have hsum : subMod n (addMod n pq.2.2 (subMod n x.2 pq.1.2)) x.2 = subMod n y.2 x.2 := by
        have hshift := subMod_addMod_eq n pq.1.2 pq.2.2 (subMod n x.2 pq.1.2)
        rw [addMod_subMod_eq n pq.1.2 x.2] at hshift
        rw [hshift, hdiff]
      have hstep := congrArg (addMod n x.2) hsum
      rw [addMod_subMod_eq, addMod_subMod_eq] at hstep
      exact hstep
  · intro t _ _
    show subMod n x.2 (subMod n x.2 t) = t
    have hadd : addMod n (subMod n x.2 t) t = x.2 := by
      have := addMod_subMod_eq n t x.2
      apply Fin.ext
      simpa [addMod, Nat.add_comm] using congrArg Fin.val this
    exact (subMod_eq_of_addMod_eq n (subMod n x.2 t) t x.2 hadd).symm
  · intro pq _ hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hp1, hq1⟩, hdiff⟩
    show ((x.1, subMod n x.2 (subMod n x.2 pq.1.2)), (y.1, subMod n y.2 (subMod n x.2 pq.1.2))) = pq
    have h1 : subMod n x.2 (subMod n x.2 pq.1.2) = pq.1.2 := by
      have hadd : addMod n (subMod n x.2 pq.1.2) pq.1.2 = x.2 := by
        have := addMod_subMod_eq n pq.1.2 x.2
        apply Fin.ext
        simpa [addMod, Nat.add_comm] using congrArg Fin.val this
      exact (subMod_eq_of_addMod_eq n (subMod n x.2 pq.1.2) pq.1.2 x.2 hadd).symm
    have h2 : subMod n y.2 (subMod n x.2 pq.1.2) = pq.2.2 := by
      have hshift : addMod n pq.2.2 (subMod n x.2 pq.1.2) = y.2 := by
        have hsum : subMod n (addMod n pq.2.2 (subMod n x.2 pq.1.2)) x.2 = subMod n y.2 x.2 := by
          have hs := subMod_addMod_eq n pq.1.2 pq.2.2 (subMod n x.2 pq.1.2)
          rw [addMod_subMod_eq n pq.1.2 x.2] at hs
          rw [hs, hdiff]
        have hst := congrArg (addMod n x.2) hsum
        rw [addMod_subMod_eq, addMod_subMod_eq] at hst
        exact hst
      have hadd : addMod n (subMod n x.2 pq.1.2) pq.2.2 = y.2 := by
        apply Fin.ext
        simpa [addMod, Nat.add_comm] using congrArg Fin.val hshift
      exact (subMod_eq_of_addMod_eq n (subMod n x.2 pq.1.2) pq.2.2 y.2 hadd).symm
    cases pq with
    | mk p q =>
      cases p; cases q
      simp only [Prod.mk.injEq] at hp1 hq1 h1 h2 ⊢
      exact ⟨⟨hp1.symm, h1⟩, ⟨hq1.symm, h2⟩⟩

def developCyclic {α : Type} (n : Nat) (S : List (List (α × Fin n))) : List (List (α × Fin n)) :=
  bindL S (fun b => (finRange n).map (fun t => b.map (shiftPt n t)))

theorem developCyclic_pair_count_bind {α : Type} [DecidableEq α] (n : Nat)
    (S : List (List (α × Fin n))) (hnd : ∀ b ∈ S, Nodup b) (x y : α × Fin n) :
    ((developCyclic n S).filter (fun blk => decide (x ∈ blk) && decide (y ∈ blk))).length =
    ((bindL S orderedPairs).filter
      (fun pq => decide (pq.1.1 = x.1) && decide (pq.2.1 = y.1) &&
                 decide (subMod n pq.2.2 pq.1.2 = subMod n y.2 x.2))).length := by
  unfold developCyclic
  rw [filter_bindL, length_bindL, filter_bindL, length_bindL]
  apply foldr_add_eq_sum
  intro b hb
  exact shift_block_pair_count n b (hnd b hb) x y

/-- Same theorem restricting `orderedPairs` to off-diagonal pairs `pq.1 ≠ pq.2`,
    valid whenever `x ≠ y`. -/
def offDiagPairs {α : Type} [DecidableEq α] {n : Nat} (b : List (α × Fin n)) :
    List ((α × Fin n) × (α × Fin n)) :=
  (orderedPairs b).filter (fun pq => !(decide (pq.1.1 = pq.2.1) && pq.1.2.val == pq.2.2.val))

theorem developCyclic_offdiag_count {α : Type} [DecidableEq α] (n : Nat)
    (S : List (List (α × Fin n))) (hnd : ∀ b ∈ S, Nodup b) (x y : α × Fin n) (hxy : x ≠ y) :
    ((developCyclic n S).filter (fun blk => decide (x ∈ blk) && decide (y ∈ blk))).length =
    ((bindL S offDiagPairs).filter
      (fun pq => decide (pq.1.1 = x.1) && decide (pq.2.1 = y.1) &&
                 decide (subMod n pq.2.2 pq.1.2 = subMod n y.2 x.2))).length := by
  refine (developCyclic_pair_count_bind n S hnd x y).trans ?_
  rw [filter_bindL, length_bindL, filter_bindL, length_bindL]
  apply foldr_add_eq_sum
  intro b _
  unfold offDiagPairs
  have hsub : ∀ l : List ((α × Fin n) × (α × Fin n)),
      (l.filter (fun pq => decide (pq.1.1 = x.1) && decide (pq.2.1 = y.1) &&
                           decide (subMod n pq.2.2 pq.1.2 = subMod n y.2 x.2))) =
      ((l.filter (fun pq => !(decide (pq.1.1 = pq.2.1) && pq.1.2.val == pq.2.2.val))).filter
        (fun pq => decide (pq.1.1 = x.1) && decide (pq.2.1 = y.1) &&
                   decide (subMod n pq.2.2 pq.1.2 = subMod n y.2 x.2))) := by
    intro l
    induction l with
    | nil => rfl
    | cons pq t ih =>
      simp only [List.filter]
      by_cases hne : pq.1 = pq.2
      · have hdec_false : (!(decide (pq.1.1 = pq.2.1) && pq.1.2.val == pq.2.2.val)) = false := by
          rw [hne]; simp
        have hp_false : (decide (pq.1.1 = x.1) && decide (pq.2.1 = y.1) &&
                         decide (subMod n pq.2.2 pq.1.2 = subMod n y.2 x.2)) = false := by
          cases h : (decide (pq.1.1 = x.1) && decide (pq.2.1 = y.1) &&
                     decide (subMod n pq.2.2 pq.1.2 = subMod n y.2 x.2)) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with ⟨⟨h1, h2⟩, hd⟩
            rw [hne] at h1 hd
            have h0 : (subMod n y.2 x.2).val = 0 := by
              rw [← hd]
              exact (subMod_eq_zero_iff n pq.2.2 pq.2.2).mpr rfl
            have hyx : y.2 = x.2 := (subMod_eq_zero_iff n y.2 x.2).mp h0
            have h12 : x.1 = y.1 := h1.symm.trans h2
            exact absurd (Prod.ext h12 hyx.symm) hxy
        rw [hdec_false, hp_false]
        exact ih
      · have hdec_true : (!(decide (pq.1.1 = pq.2.1) && pq.1.2.val == pq.2.2.val)) = true := by
          cases h : (decide (pq.1.1 = pq.2.1) && pq.1.2.val == pq.2.2.val) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
            exact absurd (Prod.ext h.1 (Fin.ext h.2)) hne
        rw [hdec_true]
        simp only [List.filter]
        cases decide (pq.1.1 = x.1) && decide (pq.2.1 = y.1) &&
              decide (subMod n pq.2.2 pq.1.2 = subMod n y.2 x.2) <;> simp [ih]
  rw [hsub]

-- ============================================================================
-- 4. Two-Layer Cyclic 5-GDD Theorem (g = 14 and g = 18)
--    Using O(N log N) Pure-Kernel Merge Sort!
-- ============================================================================

def twoLayerEnc (g n : Nat) (h : 2 * n = 11 * g) (p : Bool × Fin n) : Fin (11 * g) :=
  ⟨(if p.1 then n else 0) + p.2.val, by
    rcases p with ⟨l, i⟩
    have hi := i.isLt
    cases l <;> simp <;> omega⟩

def twoLayerDec (g n : Nat) (h : 2 * n = 11 * g) (x : Fin (11 * g)) : Bool × Fin n :=
  if hlt : x.val < n then
    (false, ⟨x.val, hlt⟩)
  else
    (true, ⟨x.val - n, by have := x.isLt; omega⟩)

theorem twoLayerEnc_dec (g n : Nat) (h : 2 * n = 11 * g) (x : Fin (11 * g)) :
    twoLayerEnc g n h (twoLayerDec g n h x) = x := by
  unfold twoLayerDec twoLayerEnc
  split
  · apply Fin.ext; simp
  · apply Fin.ext; simp; omega

theorem twoLayerDec_enc (g n : Nat) (h : 2 * n = 11 * g) (p : Bool × Fin n) :
    twoLayerDec g n h (twoLayerEnc g n h p) = p := by
  rcases p with ⟨l, i⟩
  unfold twoLayerEnc twoLayerDec
  cases l with
  | false => simp [i.isLt]
  | true =>
    have hnot : ¬ (n + i.val < n) := by omega
    simp only [↓reduceIte, dif_neg hnot, Prod.mk.injEq, true_and]
    apply Fin.ext
    show n + i.val - n = i.val
    omega

theorem twoLayerEnc_inj (g n : Nat) (h : 2 * n = 11 * g) (p q : Bool × Fin n)
    (heq : twoLayerEnc g n h p = twoLayerEnc g n h q) : p = q := by
  have := congrArg (twoLayerDec g n h) heq
  rw [twoLayerDec_enc, twoLayerDec_enc] at this
  exact this

theorem twoLayer_mod11 (g n : Nat) (h : 2 * n = 11 * g) (h11 : n % 11 = 0)
    (p : Bool × Fin n) : (twoLayerEnc g n h p).val % 11 = p.2.val % 11 := by
  rcases p with ⟨l, i⟩
  unfold twoLayerEnc
  cases l with
  | false => simp
  | true => simp [Nat.add_mod, h11]

theorem subMod_mod11_zero_iff (n : Nat) (h11 : n % 11 = 0) (a b : Fin n) :
    (subMod n a b).val % 11 = 0 ↔ a.val % 11 = b.val % 11 := by
  have hb := b.isLt
  have hmod11 : ((a.val + n - b.val) % n) % 11 = (a.val + n - b.val) % 11 := by
    have hdiv : 11 ∣ n := ⟨n / 11, by omega⟩
    exact Nat.mod_mod_of_dvd (a.val + n - b.val) hdiv
  change ((a.val + n - b.val) % n) % 11 = 0 ↔ a.val % 11 = b.val % 11
  rw [hmod11]
  omega

def twoLayerKey (n : Nat) (pq : (Bool × Fin n) × (Bool × Fin n)) : Nat :=
  ((if pq.1.1 then 2 else 0) + (if pq.2.1 then 1 else 0)) * n + (subMod n pq.2.2 pq.1.2).val

def twoLayerTarget (n : Nat) : List Nat :=
  (ascRangeAux 0 (4 * n)).filter (fun k => (k % n) % 11 != 0)

theorem mem_twoLayerTarget (n k : Nat) :
    k ∈ twoLayerTarget n ↔ k < 4 * n ∧ (k % n) % 11 ≠ 0 := by
  unfold twoLayerTarget
  rw [List.mem_filter, mem_ascRangeAux]
  simp only [bne_iff_ne, ne_eq, Nat.zero_le, true_and, Nat.zero_add]

theorem nodup_twoLayerTarget (n : Nat) : Nodup (twoLayerTarget n) :=
  nodup_filter _ _ (nodup_ascRangeAux 0 (4 * n))

theorem twoLayer_theorem (g n : Nat) (h2n : 2 * n = 11 * g) (h11 : n % 11 = 0)
    (S : List (List (Bool × Fin n)))
    (hlenS : S.length = g)
    (hS5 : S.all (fun b => b.length == 5 && isNodup b) = true)
    (hsort_b : (msortFuel 10 ((bindL S offDiagPairs).map (twoLayerKey n)) == twoLayerTarget n) = true) :
    Is5GDD g ((developCyclic n S).map (fun b => b.map (twoLayerEnc g n h2n))) := by
  have hsort : msortFuel 10 ((bindL S offDiagPairs).map (twoLayerKey n)) = twoLayerTarget n := by
    simpa using hsort_b
  have hS_nd : ∀ b ∈ S, b.length = 5 ∧ Nodup b := by
    intro b hb
    have h1 := List.all_eq_true.mp hS5 b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1, nodup_of_isNodup b h1.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map]
    unfold developCyclic
    rw [length_bindL]
    have hlen_each : ∀ b ∈ S, ((finRange n).map (fun t => b.map (shiftPt n t))).length = n := by
      intro b _
      rw [List.length_map, length_finRange]
    rw [foldr_add_eq_sum S _ (fun _ => n) hlen_each, foldr_add_const, hlenS]
    have hprod : 2 * (g * n) = 11 * g * g := by
      calc 2 * (g * n) = g * (2 * n) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 g, Nat.mul_assoc]
        _ = g * (11 * g) := by rw [h2n]
        _ = 11 * g * g := by rw [Nat.mul_comm g (11 * g)]
    omega
  · intro blk hblk
    rcases List.mem_map.mp hblk with ⟨b', hb', rfl⟩
    unfold developCyclic at hb'
    rcases mem_bindL.mp hb' with ⟨b, hb, ht⟩
    rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
    have ⟨hl, hnd⟩ := hS_nd b hb
    refine ⟨by simp [hl], ?_⟩
    exact nodup_map_of_inj (twoLayerEnc_inj g n h2n) (nodup_map_of_inj (shiftPt_inj n t) hnd)
  · intro x y hxy
    let px := twoLayerDec g n h2n x
    let py := twoLayerDec g n h2n y
    have hpx_eq : twoLayerEnc g n h2n px = x := twoLayerEnc_dec g n h2n x
    have hpy_eq : twoLayerEnc g n h2n py = y := twoLayerEnc_dec g n h2n y
    have hpxpy : px ≠ py := fun h => hxy (by rw [← hpx_eq, ← hpy_eq, h])
    rw [filter_length_map]
    have hfilt : (fun b : List (Bool × Fin n) =>
        decide (x ∈ b.map (twoLayerEnc g n h2n)) && decide (y ∈ b.map (twoLayerEnc g n h2n))) =
        (fun b => decide (px ∈ b) && decide (py ∈ b)) := by
      funext b
      rw [← hpx_eq, ← hpy_eq]
      simp only [mem_map_iff_of_inj (twoLayerEnc_inj g n h2n)]
    rw [hfilt, developCyclic_offdiag_count n S (fun b hb => (hS_nd b hb).2) px py hpxpy]
    let tag : Nat := (if px.1 then 2 else 0) + (if py.1 then 1 else 0)
    let d : Fin n := subMod n py.2 px.2
    let key : Nat := tag * n + d.val
    have hcnt_eq :
        ((bindL S offDiagPairs).filter
          (fun pq => decide (pq.1.1 = px.1) && decide (pq.2.1 = py.1) &&
                     decide (subMod n pq.2.2 pq.1.2 = d))).length =
        countNat ((bindL S offDiagPairs).map (twoLayerKey n)) key := by
      unfold countNat
      rw [filter_length_map]
      have hpred :
          (fun pq => decide (pq.1.1 = px.1) && decide (pq.2.1 = py.1) &&
                     decide (subMod n pq.2.2 pq.1.2 = d)) =
          (fun pq => twoLayerKey n pq == key) := by
        funext pq
        unfold twoLayerKey
        have hdlt := d.isLt
        have hpqlt := (subMod n pq.2.2 pq.1.2).isLt
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hdlt
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; rw [h1, h2, h3]
        · intro heq
          have hq : ((if pq.1.1 then 2 else 0) + (if pq.2.1 then 1 else 0)) = tag := by
            have hdiv : (((if pq.1.1 then 2 else 0) + (if pq.2.1 then 1 else 0)) * n + (subMod n pq.2.2 pq.1.2).val) / n =
                        (tag * n + d.val) / n := congrArg (· / n) heq
            rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hpqlt, Nat.add_zero] at hdiv
            rw [Nat.mul_comm tag n, Nat.mul_add_div hn, Nat.div_eq_of_lt hdlt, Nat.add_zero] at hdiv
            exact hdiv
          have hr : (subMod n pq.2.2 pq.1.2).val = d.val := by rw [hq] at heq; omega
          have h12 : pq.1.1 = px.1 ∧ pq.2.1 = py.1 := by
            dsimp only [tag] at hq
            cases h1 : pq.1.1 <;> cases h2 : pq.2.1 <;> cases h3 : px.1 <;> cases h4 : py.1 <;>
              simp [h1, h2, h3, h4] at hq ⊢
          exact ⟨h12, Fin.ext hr⟩
      rw [hpred]
    rw [hcnt_eq, ← countNat_msortFuel 10, hsort, countNat_of_nodup (nodup_twoLayerTarget n)]
    have hlt4 : key < 4 * n := by
      have hdlt := d.isLt
      have htaglt : tag < 4 := by
        dsimp only [tag]
        cases px.1 <;> cases py.1 <;> decide
      calc key = tag * n + d.val := rfl
        _ < tag * n + n := Nat.add_lt_add_left hdlt _
        _ = (tag + 1) * n := by rw [Nat.succ_mul]
        _ ≤ 4 * n := Nat.mul_le_mul_right n (by omega)
    have hkeymod : key % n = d.val := by
      have hdlt := d.isLt
      show (tag * n + d.val) % n = d.val
      rw [Nat.mul_comm tag n, Nat.mul_add_mod, Nat.mod_eq_of_lt hdlt]
    have hmod_iff : d.val % 11 = 0 ↔ x.val % 11 = y.val % 11 := by
      rw [← hpx_eq, ← hpy_eq, twoLayer_mod11 g n h2n h11 px, twoLayer_mod11 g n h2n h11 py]
      exact (subMod_mod11_zero_iff n h11 py.2 px.2).trans eq_comm
    have hmem_iff : key ∈ twoLayerTarget n ↔ key < 4 * n ∧ d.val % 11 ≠ 0 := by
      rw [mem_twoLayerTarget, hkeymod]
    by_cases h11eq : x.val % 11 = y.val % 11
    · have hd0 : d.val % 11 = 0 := hmod_iff.mpr h11eq
      have hnotmem : key ∉ twoLayerTarget n := fun hm => (hmem_iff.mp hm).2 hd0
      simp [h11eq, hnotmem]
    · have hdne : d.val % 11 ≠ 0 := fun h0 => h11eq (hmod_iff.mp h0)
      have hmem : key ∈ twoLayerTarget n := hmem_iff.mpr ⟨hlt4, hdne⟩
      simp [h11eq, hmem]

-- ============================================================================
-- 5. Instantiate g = 14 (n = 77) and g = 18 (n = 99)
-- ============================================================================

def mkTwoLayer (n : Nat) (hn : 0 < n) (rows : List (List Nat)) : List (List (Bool × Fin n)) :=
  let toP (x : Nat) : Bool × Fin n :=
    (x ≥ n, ⟨x % n, Nat.mod_lt _ hn⟩)
  let swap (x : Nat) : Bool × Fin n :=
    (x < n, ⟨x % n, Nat.mod_lt _ hn⟩)
  rows.map (fun r => r.map toP) ++ (rows.drop 4).map (fun r => r.map swap)

def raw14 : List (List Nat) :=
  [[56, 57, 48, 51, 88],
   [0, 45, 98, 93, 101],
   [0, 46, 131, 140, 146],
   [0, 15, 106, 138, 137],
   [0, 78, 80, 90, 118],
   [0, 89, 115, 119, 139],
   [0, 25, 82, 96, 152],
   [0, 34, 81, 129, 145],
   [0, 84, 103, 126, 144]]

def raw18 : List (List Nat) :=
  [[18, 83, 56, 76, 146],
   [72, 47, 191, 126, 119],
   [54, 70, 167, 185, 106],
   [90, 9, 191, 117, 175],
   [0, 168, 117, 122, 116],
   [0, 120, 139, 141, 149],
   [0, 24, 104, 188, 191],
   [0, 107, 111, 142, 170],
   [0, 9, 102, 145, 159],
   [0, 103, 140, 172, 185],
   [0, 39, 100, 123, 173]]

def starters14 : List (List (Bool × Fin 77)) := mkTwoLayer 77 (by decide) raw14
def starters18 : List (List (Bool × Fin 99)) := mkTwoLayer 99 (by decide) raw18

set_option maxRecDepth 2000 in
theorem valid_5gdd_14 :
    Is5GDD 14 ((developCyclic 77 starters14).map (fun b => b.map (twoLayerEnc 14 77 (by decide)))) :=
  twoLayer_theorem 14 77 (by decide) (by decide) starters14 (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
theorem valid_5gdd_18 :
    Is5GDD 18 ((developCyclic 99 starters18).map (fun b => b.map (twoLayerEnc 18 99 (by decide)))) :=
  twoLayer_theorem 18 99 (by decide) (by decide) starters18 (by decide) (by decide) (by decide)

theorem exists_5gdd_14 : ∃ B : List (List (Fin 154)), Is5GDD 14 B := ⟨_, valid_5gdd_14⟩
theorem exists_5gdd_18 : ∃ B : List (List (Fin 198)), Is5GDD 18 B := ⟨_, valid_5gdd_18⟩

#print axioms exists_5gdd_14
#print axioms exists_5gdd_18

-- ============================================================================
-- 6. Pure-Kernel Proof of 5-GDD of type 58^11
--    (GF(8) Master {5,7,9}-GDD of type 8^2 6^7 + 5 Local Designs + WFC)
-- ============================================================================

-- 6a. Local design specifications on `Fin s × Fin 11`

def IsLocalFill (s : Nat) (F : List (List (Fin s × Fin 11))) : Prop :=
  F.length = 11 * s * s / 2 ∧
  (∀ b ∈ F, b.length = 5 ∧ Nodup b) ∧
  (∀ x y : Fin s × Fin 11, x ≠ y →
    (F.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      if x.2 = y.2 then 0 else 1)

def IsLocalGrid (k : Nat) (G : List (List (Fin k × Fin 11))) : Prop :=
  G.length = k * (k - 1) * 11 / 2 ∧
  (∀ b ∈ G, b.length = 5 ∧ Nodup b) ∧
  (∀ x y : Fin k × Fin 11, x ≠ y →
    (G.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      if x.1 ≠ y.1 ∧ x.2 ≠ y.2 then 1 else 0)

-- 6b. Z_11 translation theorem for fill(6), grid(5), grid(7)

def z11Key (m : Nat) (pq : (Fin m × Fin 11) × (Fin m × Fin 11)) : Nat :=
  (pq.1.1.val * m + pq.2.1.val) * 11 + (subMod 11 pq.2.2 pq.1.2).val

def z11FillTarget (m : Nat) : List Nat :=
  (ascRangeAux 0 (m * m * 11)).filter (fun k => k % 11 != 0)

def z11GridTarget (m : Nat) : List Nat :=
  (ascRangeAux 0 (m * m * 11)).filter (fun k => (k / 11) / m != (k / 11) % m && k % 11 != 0)

theorem nodup_z11FillTarget (m : Nat) : Nodup (z11FillTarget m) :=
  nodup_filter _ _ (nodup_ascRangeAux 0 (m * m * 11))

theorem nodup_z11GridTarget (m : Nat) : Nodup (z11GridTarget m) :=
  nodup_filter _ _ (nodup_ascRangeAux 0 (m * m * 11))

theorem z11Key_decode (m : Nat) (hm : 0 < m)
    (a1 a2 b1 b2 : Fin m) (d1 d2 : Fin 11)
    (h : (a1.val * m + a2.val) * 11 + d1.val = (b1.val * m + b2.val) * 11 + d2.val) :
    a1 = b1 ∧ a2 = b2 ∧ d1 = d2 := by
  have hd1 := d1.isLt; have hd2 := d2.isLt
  have ha2 := a2.isLt; have hb2 := b2.isLt
  have h11 : 0 < 11 := by decide
  have hq1 : a1.val * m + a2.val = b1.val * m + b2.val := by
    have hdiv : ((a1.val * m + a2.val) * 11 + d1.val) / 11 =
                ((b1.val * m + b2.val) * 11 + d2.val) / 11 := congrArg (· / 11) h
    rw [Nat.mul_comm _ 11, Nat.mul_add_div h11, Nat.div_eq_of_lt hd1, Nat.add_zero] at hdiv
    rw [Nat.mul_comm _ 11, Nat.mul_add_div h11, Nat.div_eq_of_lt hd2, Nat.add_zero] at hdiv
    exact hdiv
  have hd : d1.val = d2.val := by rw [hq1] at h; omega
  have hq2 : a1.val = b1.val := by
    have hdiv : (a1.val * m + a2.val) / m = (b1.val * m + b2.val) / m := congrArg (· / m) hq1
    rw [Nat.mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt ha2, Nat.add_zero] at hdiv
    rw [Nat.mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb2, Nat.add_zero] at hdiv
    exact hdiv
  have hr2 : a2.val = b2.val := by rw [hq2] at hq1; omega
  exact ⟨Fin.ext hq2, Fin.ext hr2, Fin.ext hd⟩

theorem z11_key_lt (m : Nat) (a1 a2 : Fin m) (d : Fin 11) :
    (a1.val * m + a2.val) * 11 + d.val < m * m * 11 := by
  have h1 := a1.isLt; have h2 := a2.isLt; have hd := d.isLt
  have hlt : a1.val * m + a2.val < m * m := by
    calc a1.val * m + a2.val < a1.val * m + m := Nat.add_lt_add_left h2 _
      _ = (a1.val + 1) * m := by rw [Nat.succ_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
  calc (a1.val * m + a2.val) * 11 + d.val
      < (a1.val * m + a2.val) * 11 + 11 := Nat.add_lt_add_left hd _
    _ = (a1.val * m + a2.val + 1) * 11 := by rw [Nat.succ_mul]
    _ ≤ m * m * 11 := Nat.mul_le_mul_right 11 (by omega)

theorem z11_develop_count (m : Nat) (hm : 0 < m)
    (S : List (List (Fin m × Fin 11))) (hnd : ∀ b ∈ S, Nodup b)
    (x y : Fin m × Fin 11) (hxy : x ≠ y) :
    ((developCyclic 11 S).filter (fun blk => decide (x ∈ blk) && decide (y ∈ blk))).length =
    countNat ((bindL S offDiagPairs).map (z11Key m))
      ((x.1.val * m + y.1.val) * 11 + (subMod 11 y.2 x.2).val) := by
  rw [developCyclic_offdiag_count 11 S hnd x y hxy]
  unfold countNat
  rw [filter_length_map]
  have hpred :
      (fun pq => decide (pq.1.1 = x.1) && decide (pq.2.1 = y.1) &&
                 decide (subMod 11 pq.2.2 pq.1.2 = subMod 11 y.2 x.2)) =
      (fun pq => z11Key m pq == (x.1.val * m + y.1.val) * 11 + (subMod 11 y.2 x.2).val) := by
    funext pq
    unfold z11Key
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [h1, h2, h3]
    · intro h
      rcases z11Key_decode m hm pq.1.1 pq.2.1 x.1 y.1 (subMod 11 pq.2.2 pq.1.2) (subMod 11 y.2 x.2) h with
        ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rw [hpred]

theorem z11_fill_theorem (m : Nat) (hm : 0 < m)
    (S : List (List (Fin m × Fin 11)))
    (hlen : S.length * 11 = 11 * m * m / 2)
    (hS5 : S.all (fun b => b.length == 5 && isNodup b) = true)
    (hsort_b : (msortFuel 10 ((bindL S offDiagPairs).map (z11Key m)) == z11FillTarget m) = true) :
    IsLocalFill m (developCyclic 11 S) := by
  have hsort : msortFuel 10 ((bindL S offDiagPairs).map (z11Key m)) = z11FillTarget m := by
    simpa using hsort_b
  have hS_nd : ∀ b ∈ S, b.length = 5 ∧ Nodup b := by
    intro b hb
    have h1 := List.all_eq_true.mp hS5 b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1, nodup_of_isNodup b h1.2⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold developCyclic
    rw [length_bindL]
    have hl : ∀ b ∈ S, ((finRange 11).map (fun t => b.map (shiftPt 11 t))).length = 11 := by
      intro b _; rw [List.length_map, length_finRange]
    rw [foldr_add_eq_sum S _ (fun _ => 11) hl, foldr_add_const, hlen]
  · intro blk hblk
    unfold developCyclic at hblk
    rcases mem_bindL.mp hblk with ⟨b, hb, ht⟩
    rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
    have ⟨hl, hnd⟩ := hS_nd b hb
    exact ⟨by simp [hl], nodup_map_of_inj (shiftPt_inj 11 t) hnd⟩
  · intro x y hxy
    rw [z11_develop_count m hm S (fun b hb => (hS_nd b hb).2) x y hxy]
    rw [← countNat_msortFuel 10, hsort, countNat_of_nodup (nodup_z11FillTarget m)]
    let d := subMod 11 y.2 x.2
    let key := (x.1.val * m + y.1.val) * 11 + d.val
    have hlt : key < m * m * 11 := z11_key_lt m x.1 y.1 d
    have hmod : key % 11 = d.val := by
      show ((x.1.val * m + y.1.val) * 11 + d.val) % 11 = d.val
      rw [Nat.mul_comm _ 11, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
    have hmem_iff : key ∈ z11FillTarget m ↔ key < m * m * 11 ∧ d.val ≠ 0 := by
      unfold z11FillTarget
      rw [List.mem_filter, mem_ascRangeAux, hmod]
      simp only [bne_iff_ne, ne_eq, Nat.zero_le, true_and, Nat.zero_add]
    change (if key ∈ z11FillTarget m then 1 else 0) = if x.2 = y.2 then 0 else 1
    by_cases hteq : x.2 = y.2
    · have hd0 : d.val = 0 := (subMod_eq_zero_iff 11 y.2 x.2).mpr hteq.symm
      have hnm : key ∉ z11FillTarget m := fun h => (hmem_iff.mp h).2 hd0
      rw [if_neg hnm, if_pos hteq]
    · have hdne : d.val ≠ 0 := fun h0 => hteq ((subMod_eq_zero_iff 11 y.2 x.2).mp h0).symm
      have hm' : key ∈ z11FillTarget m := hmem_iff.mpr ⟨hlt, hdne⟩
      rw [if_pos hm', if_neg hteq]

theorem z11_grid_theorem (m : Nat) (hm : 0 < m)
    (S : List (List (Fin m × Fin 11)))
    (hlen : S.length * 11 = m * (m - 1) * 11 / 2)
    (hS5 : S.all (fun b => b.length == 5 && isNodup b) = true)
    (hsort_b : (msortFuel 10 ((bindL S offDiagPairs).map (z11Key m)) == z11GridTarget m) = true) :
    IsLocalGrid m (developCyclic 11 S) := by
  have hsort : msortFuel 10 ((bindL S offDiagPairs).map (z11Key m)) = z11GridTarget m := by
    simpa using hsort_b
  have hS_nd : ∀ b ∈ S, b.length = 5 ∧ Nodup b := by
    intro b hb
    have h1 := List.all_eq_true.mp hS5 b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1, nodup_of_isNodup b h1.2⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold developCyclic
    rw [length_bindL]
    have hl : ∀ b ∈ S, ((finRange 11).map (fun t => b.map (shiftPt 11 t))).length = 11 := by
      intro b _; rw [List.length_map, length_finRange]
    rw [foldr_add_eq_sum S _ (fun _ => 11) hl, foldr_add_const, hlen]
  · intro blk hblk
    unfold developCyclic at hblk
    rcases mem_bindL.mp hblk with ⟨b, hb, ht⟩
    rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
    have ⟨hl, hnd⟩ := hS_nd b hb
    exact ⟨by simp [hl], nodup_map_of_inj (shiftPt_inj 11 t) hnd⟩
  · intro x y hxy
    rw [z11_develop_count m hm S (fun b hb => (hS_nd b hb).2) x y hxy]
    rw [← countNat_msortFuel 10, hsort, countNat_of_nodup (nodup_z11GridTarget m)]
    let d := subMod 11 y.2 x.2
    let key := (x.1.val * m + y.1.val) * 11 + d.val
    have hlt : key < m * m * 11 := z11_key_lt m x.1 y.1 d
    have h11 : 0 < 11 := by decide
    have hmod11 : key % 11 = d.val := by
      show ((x.1.val * m + y.1.val) * 11 + d.val) % 11 = d.val
      rw [Nat.mul_comm _ 11, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
    have hdiv11 : key / 11 = x.1.val * m + y.1.val := by
      show ((x.1.val * m + y.1.val) * 11 + d.val) / 11 = x.1.val * m + y.1.val
      rw [Nat.mul_comm _ 11, Nat.mul_add_div h11, Nat.div_eq_of_lt d.isLt, Nat.add_zero]
    have hdivm : (key / 11) / m = x.1.val := by
      rw [hdiv11, Nat.mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt y.1.isLt, Nat.add_zero]
    have hmodm : (key / 11) % m = y.1.val := by
      rw [hdiv11, Nat.mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt y.1.isLt]
    have hmem_iff : key ∈ z11GridTarget m ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
      unfold z11GridTarget
      rw [List.mem_filter, mem_ascRangeAux, hdivm, hmodm, hmod11]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.zero_le, true_and, Nat.zero_add]
      constructor
      · rintro ⟨_, hr, hd⟩
        exact ⟨fun h => hr (congrArg Fin.val h), fun h => hd ((subMod_eq_zero_iff 11 y.2 x.2).mpr h.symm)⟩
      · rintro ⟨hr, ht⟩
        exact ⟨hlt, fun hv => hr (Fin.ext hv), fun h0 => ht ((subMod_eq_zero_iff 11 y.2 x.2).mp h0).symm⟩
    by_cases hcond : x.1 ≠ y.1 ∧ x.2 ≠ y.2
    · have hm' : key ∈ z11GridTarget m := hmem_iff.mpr hcond
      simp [hcond, hm']
    · have hnm : key ∉ z11GridTarget m := fun h => hcond (hmem_iff.mp h)
      simp [hcond, hnm]

-- 6c. Cyclic mod 88 theorem for fill(8) and cyclic mod 99 theorem for grid(9)

def unitKey (n : Nat) (pq : (Unit × Fin n) × (Unit × Fin n)) : Nat :=
  (subMod n pq.2.2 pq.1.2).val

def enc88 (p : Unit × Fin 88) : Fin 8 × Fin 11 :=
  (⟨p.2.val / 11, by have := p.2.isLt; omega⟩, ⟨p.2.val % 11, Nat.mod_lt _ (by decide)⟩)

def dec88 (q : Fin 8 × Fin 11) : Unit × Fin 88 :=
  ((), ⟨q.1.val * 11 + q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩)

theorem enc88_dec88 (q : Fin 8 × Fin 11) : enc88 (dec88 q) = q := by
  rcases q with ⟨r, t⟩
  apply Prod.ext <;> apply Fin.ext <;> (have _ := r.isLt; have _ := t.isLt; show _ = _; dsimp [enc88, dec88]; omega)

theorem dec88_enc88 (p : Unit × Fin 88) : dec88 (enc88 p) = p := by
  rcases p with ⟨⟨⟩, x⟩
  apply Prod.ext
  · rfl
  · apply Fin.ext
    have _ := x.isLt; dsimp [enc88, dec88]; omega

theorem enc88_inj (p q : Unit × Fin 88) (h : enc88 p = enc88 q) : p = q := by
  have := congrArg dec88 h; rw [dec88_enc88, dec88_enc88] at this; exact this

def fill8Target : List Nat := (ascRangeAux 0 88).filter (fun d => d % 11 != 0)

theorem nodup_fill8Target : Nodup fill8Target :=
  nodup_filter _ _ (nodup_ascRangeAux 0 88)

theorem cyclic_fill8_theorem (S : List (List (Unit × Fin 88)))
    (hlen : S.length = 4)
    (hS5 : S.all (fun b => b.length == 5 && isNodup b) = true)
    (hsort_b : (msortFuel 8 ((bindL S offDiagPairs).map (unitKey 88)) == fill8Target) = true) :
    IsLocalFill 8 ((developCyclic 88 S).map (fun b => b.map enc88)) := by
  have hsort : msortFuel 8 ((bindL S offDiagPairs).map (unitKey 88)) = fill8Target := by
    simpa using hsort_b
  have hS_nd : ∀ b ∈ S, b.length = 5 ∧ Nodup b := by
    intro b hb
    have h1 := List.all_eq_true.mp hS5 b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1, nodup_of_isNodup b h1.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map]
    unfold developCyclic
    rw [length_bindL]
    have hl : ∀ b ∈ S, ((finRange 88).map (fun t => b.map (shiftPt 88 t))).length = 88 := by
      intro b _; rw [List.length_map, length_finRange]
    rw [foldr_add_eq_sum S _ (fun _ => 88) hl, foldr_add_const, hlen]
  · intro blk hblk
    rcases List.mem_map.mp hblk with ⟨b', hb', rfl⟩
    unfold developCyclic at hb'
    rcases mem_bindL.mp hb' with ⟨b, hb, ht⟩
    rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
    have ⟨hl, hnd⟩ := hS_nd b hb
    exact ⟨by simp [hl], nodup_map_of_inj enc88_inj (nodup_map_of_inj (shiftPt_inj 88 t) hnd)⟩
  · intro x y hxy
    let px := dec88 x; let py := dec88 y
    have hpx : enc88 px = x := enc88_dec88 x
    have hpy : enc88 py = y := enc88_dec88 y
    have hpxpy : px ≠ py := fun h => hxy (by rw [← hpx, ← hpy, h])
    rw [filter_length_map]
    have hfilt : (fun b : List (Unit × Fin 88) =>
        decide (x ∈ b.map enc88) && decide (y ∈ b.map enc88)) =
        (fun b => decide (px ∈ b) && decide (py ∈ b)) := by
      funext b; rw [← hpx, ← hpy]; simp only [mem_map_iff_of_inj enc88_inj]
    rw [hfilt, developCyclic_offdiag_count 88 S (fun b hb => (hS_nd b hb).2) px py hpxpy]
    let d := subMod 88 py.2 px.2
    have hcnt :
        ((bindL S offDiagPairs).filter
          (fun pq => decide (pq.1.1 = px.1) && decide (pq.2.1 = py.1) &&
                     decide (subMod 88 pq.2.2 pq.1.2 = d))).length =
        countNat ((bindL S offDiagPairs).map (unitKey 88)) d.val := by
      unfold countNat; rw [filter_length_map]
      have hp : (fun pq : (Unit × Fin 88) × (Unit × Fin 88) =>
          decide (pq.1.1 = px.1) && decide (pq.2.1 = py.1) && decide (subMod 88 pq.2.2 pq.1.2 = d)) =
          (fun pq => unitKey 88 pq == d.val) := by
        funext pq; unfold unitKey
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro ⟨_, h3⟩; exact congrArg Fin.val h3
        · intro h; exact ⟨⟨trivial, trivial⟩, Fin.ext h⟩
      rw [hp]
    rw [hcnt, ← countNat_msortFuel 8, hsort, countNat_of_nodup nodup_fill8Target]
    have hmod_iff : d.val % 11 = 0 ↔ x.2 = y.2 := by
      have h1 := subMod_mod11_zero_iff 88 (by decide) py.2 px.2
      have htx : px.2.val % 11 = x.2.val := by
        have := congrArg (fun p => p.2.val) hpx; exact this
      have hty : py.2.val % 11 = y.2.val := by
        have := congrArg (fun p => p.2.val) hpy; exact this
      rw [h1, htx, hty]
      exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
    have hmem_iff : d.val ∈ fill8Target ↔ d.val < 88 ∧ d.val % 11 ≠ 0 := by
      unfold fill8Target
      rw [List.mem_filter, mem_ascRangeAux]
      simp only [bne_iff_ne, ne_eq, Nat.zero_le, true_and, Nat.zero_add]
    by_cases hteq : x.2 = y.2
    · have hd0 : d.val % 11 = 0 := hmod_iff.mpr hteq
      have hnm : d.val ∉ fill8Target := fun h => (hmem_iff.mp h).2 hd0
      simp [hteq, hnm]
    · have hdne : d.val % 11 ≠ 0 := fun h0 => hteq (hmod_iff.mp h0)
      have hm' : d.val ∈ fill8Target := hmem_iff.mpr ⟨d.isLt, hdne⟩
      simp [hteq, hm']

-- CRT bijection Fin 99 ↔ Fin 9 × Fin 11 (since 55 ≡ 1 mod 9, 0 mod 11; 45 ≡ 0 mod 9, 1 mod 11)
def enc99 (p : Unit × Fin 99) : Fin 9 × Fin 11 :=
  (⟨p.2.val % 9, Nat.mod_lt _ (by decide)⟩, ⟨p.2.val % 11, Nat.mod_lt _ (by decide)⟩)

def dec99 (q : Fin 9 × Fin 11) : Unit × Fin 99 :=
  ((), ⟨(55 * q.1.val + 45 * q.2.val) % 99, Nat.mod_lt _ (by decide)⟩)

theorem enc99_dec99 (q : Fin 9 × Fin 11) : enc99 (dec99 q) = q := by
  rcases q with ⟨r, t⟩
  have hr := r.isLt; have ht := t.isLt
  apply Prod.ext <;> apply Fin.ext <;> (show _ = _; dsimp [enc99, dec99]; omega)

theorem dec99_enc99 (p : Unit × Fin 99) : dec99 (enc99 p) = p := by
  rcases p with ⟨⟨⟩, x⟩
  have _ := x.isLt
  apply Prod.ext
  · rfl
  · apply Fin.ext
    show (55 * (x.val % 9) + 45 * (x.val % 11)) % 99 = x.val
    omega

theorem enc99_inj (p q : Unit × Fin 99) (h : enc99 p = enc99 q) : p = q := by
  have := congrArg dec99 h; rw [dec99_enc99, dec99_enc99] at this; exact this

def grid9Target : List Nat := (ascRangeAux 0 99).filter (fun d => d % 9 != 0 && d % 11 != 0)

theorem nodup_grid9Target : Nodup grid9Target :=
  nodup_filter _ _ (nodup_ascRangeAux 0 99)

theorem subMod_mod9_zero_iff (a b : Fin 99) :
    (subMod 99 a b).val % 9 = 0 ↔ a.val % 9 = b.val % 9 := by
  have hb := b.isLt
  have hmod9 : ((a.val + 99 - b.val) % 99) % 9 = (a.val + 99 - b.val) % 9 :=
    Nat.mod_mod_of_dvd (a.val + 99 - b.val) ⟨11, by decide⟩
  change ((a.val + 99 - b.val) % 99) % 9 = 0 ↔ a.val % 9 = b.val % 9
  rw [hmod9]
  omega

theorem cyclic_grid9_theorem (S : List (List (Unit × Fin 99)))
    (hlen : S.length = 4)
    (hS5 : S.all (fun b => b.length == 5 && isNodup b) = true)
    (hsort_b : (msortFuel 8 ((bindL S offDiagPairs).map (unitKey 99)) == grid9Target) = true) :
    IsLocalGrid 9 ((developCyclic 99 S).map (fun b => b.map enc99)) := by
  have hsort : msortFuel 8 ((bindL S offDiagPairs).map (unitKey 99)) = grid9Target := by
    simpa using hsort_b
  have hS_nd : ∀ b ∈ S, b.length = 5 ∧ Nodup b := by
    intro b hb
    have h1 := List.all_eq_true.mp hS5 b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1, nodup_of_isNodup b h1.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map]
    unfold developCyclic
    rw [length_bindL]
    have hl : ∀ b ∈ S, ((finRange 99).map (fun t => b.map (shiftPt 99 t))).length = 99 := by
      intro b _; rw [List.length_map, length_finRange]
    rw [foldr_add_eq_sum S _ (fun _ => 99) hl, foldr_add_const, hlen]
  · intro blk hblk
    rcases List.mem_map.mp hblk with ⟨b', hb', rfl⟩
    unfold developCyclic at hb'
    rcases mem_bindL.mp hb' with ⟨b, hb, ht⟩
    rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
    have ⟨hl, hnd⟩ := hS_nd b hb
    exact ⟨by simp [hl], nodup_map_of_inj enc99_inj (nodup_map_of_inj (shiftPt_inj 99 t) hnd)⟩
  · intro x y hxy
    let px := dec99 x; let py := dec99 y
    have hpx : enc99 px = x := enc99_dec99 x
    have hpy : enc99 py = y := enc99_dec99 y
    have hpxpy : px ≠ py := fun h => hxy (by rw [← hpx, ← hpy, h])
    rw [filter_length_map]
    have hfilt : (fun b : List (Unit × Fin 99) =>
        decide (x ∈ b.map enc99) && decide (y ∈ b.map enc99)) =
        (fun b => decide (px ∈ b) && decide (py ∈ b)) := by
      funext b; rw [← hpx, ← hpy]; simp only [mem_map_iff_of_inj enc99_inj]
    rw [hfilt, developCyclic_offdiag_count 99 S (fun b hb => (hS_nd b hb).2) px py hpxpy]
    let d := subMod 99 py.2 px.2
    have hcnt :
        ((bindL S offDiagPairs).filter
          (fun pq => decide (pq.1.1 = px.1) && decide (pq.2.1 = py.1) &&
                     decide (subMod 99 pq.2.2 pq.1.2 = d))).length =
        countNat ((bindL S offDiagPairs).map (unitKey 99)) d.val := by
      unfold countNat; rw [filter_length_map]
      have hp : (fun pq : (Unit × Fin 99) × (Unit × Fin 99) =>
          decide (pq.1.1 = px.1) && decide (pq.2.1 = py.1) && decide (subMod 99 pq.2.2 pq.1.2 = d)) =
          (fun pq => unitKey 99 pq == d.val) := by
        funext pq; unfold unitKey
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro ⟨_, h3⟩; exact congrArg Fin.val h3
        · intro h; exact ⟨⟨trivial, trivial⟩, Fin.ext h⟩
      rw [hp]
    rw [hcnt, ← countNat_msortFuel 8, hsort, countNat_of_nodup nodup_grid9Target]
    have hmod9 : d.val % 9 = 0 ↔ x.1 = y.1 := by
      have h1 := subMod_mod9_zero_iff py.2 px.2
      have hrx : px.2.val % 9 = x.1.val := congrArg (fun p => p.1.val) hpx
      have hry : py.2.val % 9 = y.1.val := congrArg (fun p => p.1.val) hpy
      rw [h1, hrx, hry]
      exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
    have hmod11 : d.val % 11 = 0 ↔ x.2 = y.2 := by
      have h1 := subMod_mod11_zero_iff 99 (by decide) py.2 px.2
      have htx : px.2.val % 11 = x.2.val := congrArg (fun p => p.2.val) hpx
      have hty : py.2.val % 11 = y.2.val := congrArg (fun p => p.2.val) hpy
      rw [h1, htx, hty]
      exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
    have hmem_iff : d.val ∈ grid9Target ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
      unfold grid9Target
      rw [List.mem_filter, mem_ascRangeAux]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.zero_le, true_and, Nat.zero_add]
      constructor
      · rintro ⟨_, h9, h11⟩
        exact ⟨fun h => h9 (hmod9.mpr h), fun h => h11 (hmod11.mpr h)⟩
      · rintro ⟨hr, ht⟩
        exact ⟨d.isLt, fun h => hr (hmod9.mp h), fun h => ht (hmod11.mp h)⟩
    by_cases hcond : x.1 ≠ y.1 ∧ x.2 ≠ y.2
    · have hm' : d.val ∈ grid9Target := hmem_iff.mpr hcond
      simp [hcond, hm']
    · have hnm : d.val ∉ grid9Target := fun h => hcond (hmem_iff.mp h)
      simp [hcond, hnm]

-- 6d. Instantiate all 5 local designs and verify in pure kernel!

def grid5Starters : List (List (Fin 5 × Fin 11)) :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map fun a =>
    (finRange 5).map fun i => (i, ⟨(i.val * a) % 11, Nat.mod_lt _ (by decide)⟩)

def grid7Seeds : List (List (Nat × Nat)) :=
  [[(2,0),(3,1),(4,2),(5,9),(6,3)],
   [(1,0),(2,7),(4,3),(5,9),(6,6)],
   [(1,0),(2,10),(3,9),(5,4),(6,8)],
   [(1,0),(2,3),(3,8),(4,6),(6,4)],
   [(1,0),(2,2),(3,10),(4,7),(5,6)],
   [(0,0),(1,5),(2,2),(5,1),(6,7)],
   [(0,0),(1,1),(2,7),(4,2),(5,4)]]

def grid7Starters : List (List (Fin 7 × Fin 11)) :=
  bindL grid7Seeds fun r => [0, 1, 2].map fun k =>
    r.map fun p =>
      let row := if p.1 == 6 then 6 else (p.1 / 3) * 3 + (p.1 + k) % 3
      (⟨row % 7, Nat.mod_lt _ (by decide)⟩, ⟨p.2 % 11, Nat.mod_lt _ (by decide)⟩)

def grid9Starters : List (List (Unit × Fin 99)) :=
  [[0,1,3,8,43], [0,4,24,34,53], [0,6,21,68,82], [0,12,25,51,83]].map fun b =>
    b.map fun x => ((), ⟨x % 99, Nat.mod_lt _ (by decide)⟩)

def fill8Starters : List (List (Unit × Fin 88)) :=
  [[0,1,3,7,59], [0,5,23,51,68], [0,8,21,35,47], [0,9,19,57,73]].map fun b =>
    b.map fun x => ((), ⟨x % 88, Nat.mod_lt _ (by decide)⟩)

def fill6Starters : List (List (Fin 6 × Fin 11)) :=
  let fixed : List (List (Fin 6 × Fin 11)) :=
    [2, 4, 10].map fun t =>
      [(0, 1), (1, 4), (2, 5), (3, 9), (4, 3)].map fun p =>
        (⟨p.1 % 6, Nat.mod_lt _ (by decide)⟩, ⟨(p.2 * t) % 11, Nat.mod_lt _ (by decide)⟩)
  let raw : List (List (Nat × Nat)) :=
    [[(0,0),(1,10),(1,3),(5,8),(5,7)],
     [(0,0),(2,4),(4,10),(4,5),(4,1)],
     [(0,0),(2,2),(4,7),(4,6),(5,3)]]
  let pow4 : Nat → Nat
    | 0 => 1 | 1 => 4 | 2 => 5 | 3 => 9 | _ => 3
  let rot : List (List (Fin 6 × Fin 11)) :=
    bindL raw fun b => [0, 1, 2, 3, 4].map fun k =>
      b.map fun p =>
        let r := if p.1 < 5 then (p.1 + k) % 5 else 5
        (⟨r % 6, Nat.mod_lt _ (by decide)⟩, ⟨(p.2 * pow4 k) % 11, Nat.mod_lt _ (by decide)⟩)
  fixed ++ rot

def grid5Blocks : List (List (Fin 5 × Fin 11)) := developCyclic 11 grid5Starters
def grid7Blocks : List (List (Fin 7 × Fin 11)) := developCyclic 11 grid7Starters
def grid9Blocks : List (List (Fin 9 × Fin 11)) := (developCyclic 99 grid9Starters).map (fun b => b.map enc99)
def fill6Blocks : List (List (Fin 6 × Fin 11)) := developCyclic 11 fill6Starters
def fill8Blocks : List (List (Fin 8 × Fin 11)) := (developCyclic 88 fill8Starters).map (fun b => b.map enc88)

set_option maxRecDepth 2000 in
theorem valid_grid5 : IsLocalGrid 5 grid5Blocks :=
  z11_grid_theorem 5 (by decide) grid5Starters (by decide) (by decide) (by decide)

set_option maxRecDepth 3000 in
theorem valid_grid7 : IsLocalGrid 7 grid7Blocks :=
  z11_grid_theorem 7 (by decide) grid7Starters (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
theorem valid_grid9 : IsLocalGrid 9 grid9Blocks :=
  cyclic_grid9_theorem grid9Starters (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
theorem valid_fill6 : IsLocalFill 6 fill6Blocks :=
  z11_fill_theorem 6 (by decide) fill6Starters (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
theorem valid_fill8 : IsLocalFill 8 fill8Blocks :=
  cyclic_fill8_theorem fill8Starters (by decide) (by decide) (by decide)

-- 6e. Master {5,7,9}-GDD of type 8^2 6^7 over GF(8) = F_2[X]/(X^3 + X + 1)

def gf8MulNat (x y : Nat) : Nat :=
  let dbl (a : Nat) : Nat := if a < 4 then a * 2 else (a * 2) ^^^ 11
  (x * (y % 2)) ^^^ (dbl x * ((y / 2) % 2)) ^^^ (dbl (dbl x) * ((y / 4) % 2))

def gf8Add (a b : Fin 8) : Fin 8 := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩
def gf8Mul (a b : Fin 8) : Fin 8 := ⟨gf8MulNat a.val b.val % 8, Nat.mod_lt _ (by decide)⟩

def gf8Inv (a : Fin 8) : Fin 8 :=
  match a.val with
  | 1 => ⟨1, by decide⟩ | 2 => ⟨5, by decide⟩ | 3 => ⟨6, by decide⟩ | 4 => ⟨7, by decide⟩
  | 5 => ⟨2, by decide⟩ | 6 => ⟨3, by decide⟩ | 7 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩

theorem filter_length_eq_zero_of_all_false {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ z ∈ l, p z = false) : (l.filter p).length = 0 := by
  induction l with
  | nil => rfl
  | cons u v ih =>
    simp only [List.filter, h u (List.Mem.head v)]
    exact ih (fun z hz => h z (List.Mem.tail u hz))

theorem filter_length_eq_one_of_iff {α : Type} (l : List α) (p : α → Bool) (a0 : α)
    (hnd : Nodup l) (hm0 : a0 ∈ l) (hiff : ∀ a, p a = true ↔ a = a0) :
    (l.filter p).length = 1 := by
  induction l with
  | nil => cases hm0
  | cons x t ih =>
    rcases hnd with ⟨hxt, hnt⟩
    cases hm0 with
    | head _ =>
      have hpx : p a0 = true := (hiff a0).mpr rfl
      simp only [List.filter, hpx, List.length]
      rw [filter_length_eq_zero_of_all_false t p]
      intro z hz
      cases hpz : p z with
      | false => rfl
      | true => exact absurd ((hiff z).mp hpz ▸ hz) hxt
    | tail _ hmt =>
      have hpx : p x = false := by
        cases h : p x with
        | false => rfl
        | true => exact absurd ((hiff x).mp h ▸ hmt) hxt
      simp only [List.filter, hpx]
      exact ih hnt hmt

theorem nodup_get_inj {α : Type} (l : List α) (hnd : Nodup l)
    (i j : Fin l.length) (h : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact absurd i.isLt (Nat.not_lt_zero _)
  | cons a t ih =>
    rcases hnd with ⟨hat, hnt⟩
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    cases iv with
    | zero =>
      cases jv with
      | zero => rfl
      | succ j' =>
        have h' : a = t.get ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := h
        exact absurd (h' ▸ List.get_mem t j' (Nat.lt_of_succ_lt_succ hj)) hat
    | succ i' =>
      cases jv with
      | zero =>
        have h' : t.get ⟨i', Nat.lt_of_succ_lt_succ hi⟩ = a := h
        exact absurd (h' ▸ List.get_mem t i' (Nat.lt_of_succ_lt_succ hi)) hat
      | succ j' =>
        have hij := ih hnt ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ h
        exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hij))

/-- All 58 master points `(x, y)` where `x : Fin 9` (`x < 8` affine, `x = 8` slope) and `y : Fin 8`. -/
def isKept (x : Fin 9) (y : Fin 8) : Bool :=
  x.val == 0 || x.val == 8 ||
    (y.val != gf8MulNat x.val x.val && y.val != gf8MulNat 2 (gf8MulNat x.val x.val))

def allCoords : List (Fin 9 × Fin 8) :=
  bindL (finRange 9) (fun x => (finRange 8).map (fun y => (x, y)))

def keptCoords : List (Fin 9 × Fin 8) :=
  allCoords.filter (fun p => isKept p.1 p.2)

theorem keptCoords_len : keptCoords.length = 58 := by decide

def coordOf58 (r : Fin 58) : Fin 9 × Fin 8 :=
  keptCoords.get (Fin.cast keptCoords_len.symm r)

/-- Exact membership in a vertical/infinity group `a : Fin 9` vs nonvertical line `(m, t)`. -/
def inGroup58 (a : Fin 9) (r : Fin 58) : Bool :=
  (coordOf58 r).1 == a

def inLine58Coord (m t : Fin 8) (p : Fin 9 × Fin 8) : Bool :=
  if p.1.val == 8 then p.2 == m
  else p.2 == gf8Add (gf8Mul m ⟨p.1.val % 8, Nat.mod_lt _ (by decide)⟩) t

def inLine58 (m t : Fin 8) (r : Fin 58) : Bool :=
  inLine58Coord m t (coordOf58 r)

def groupList (a : Fin 9) : List (Fin 58) := (finRange 58).filter (inGroup58 a)
def lineList (mt : Fin 8 × Fin 8) : List (Fin 58) := (finRange 58).filter (inLine58 mt.1 mt.2)

def allGroups58 : List (List (Fin 58)) := (finRange 9).map groupList
def allLines58 : List (List (Fin 58)) :=
  (bindL (finRange 8) (fun m => (finRange 8).map (fun t => (m, t)))).map lineList

theorem gf8_line_unique_diff_x :
    ∀ x1 x2 y1 y2 : Fin 8, x1 ≠ x2 →
      ((bindL (finRange 8) (fun m => (finRange 8).map (fun t => (m, t)))).filter
        (fun mt => decide (y1 = gf8Add (gf8Mul mt.1 x1) mt.2) &&
                   decide (y2 = gf8Add (gf8Mul mt.1 x2) mt.2))).length = 1 := by
  have hadd_inv : ∀ a b c : Fin 8, gf8Add a b = c ↔ b = gf8Add a c := by decide
  have hmul_sub : ∀ m x1 x2 : Fin 8,
      gf8Add (gf8Mul m x1) (gf8Mul m x2) = gf8Mul m (gf8Add x1 x2) := by decide
  have hsolve_m : ∀ dx dy m : Fin 8, dx ≠ ⟨0, by decide⟩ →
      (gf8Mul m dx = dy ↔ m = gf8Mul dy (gf8Inv dx)) := by decide
  have hdiff_ne : ∀ x1 x2 : Fin 8, x1 ≠ x2 → gf8Add x1 x2 ≠ ⟨0, by decide⟩ := by decide
  have hstep1 : ∀ a b c : Fin 8, gf8Add (gf8Add a c) (gf8Add b c) = gf8Add a b := by decide
  have hstep2 : ∀ a b y1 y2 : Fin 8, gf8Add a b = gf8Add y1 y2 → y2 = gf8Add b (gf8Add a y1) := by decide
  intro x1 x2 y1 y2 hne
  let m0 := gf8Mul (gf8Add y1 y2) (gf8Inv (gf8Add x1 x2))
  let t0 := gf8Add (gf8Mul m0 x1) y1
  have huniq : ∀ mt : Fin 8 × Fin 8,
      (y1 = gf8Add (gf8Mul mt.1 x1) mt.2 ∧ y2 = gf8Add (gf8Mul mt.1 x2) mt.2) ↔ mt = (m0, t0) := by
    intro ⟨m, t⟩
    constructor
    · rintro ⟨h1, h2⟩
      have ht : t = gf8Add (gf8Mul m x1) y1 := (hadd_inv (gf8Mul m x1) t y1).mp h1.symm
      have hadd12 : gf8Add y1 y2 = gf8Mul m (gf8Add x1 x2) := by
        rw [h1, h2, hstep1, hmul_sub]
      have hm : m = m0 := (hsolve_m (gf8Add x1 x2) (gf8Add y1 y2) m (hdiff_ne x1 x2 hne)).mp hadd12.symm
      subst hm
      exact Prod.ext rfl ht
    · rintro h
      cases h
      have h1 : y1 = gf8Add (gf8Mul m0 x1) t0 := ((hadd_inv (gf8Mul m0 x1) t0 y1).mpr rfl).symm
      have h2 : y2 = gf8Add (gf8Mul m0 x2) t0 := by
        have hmd : gf8Mul m0 (gf8Add x1 x2) = gf8Add y1 y2 :=
          (hsolve_m (gf8Add x1 x2) (gf8Add y1 y2) m0 (hdiff_ne x1 x2 hne)).mpr rfl
        exact hstep2 (gf8Mul m0 x1) (gf8Mul m0 x2) y1 y2 (by rw [hmul_sub, hmd])
      exact ⟨h1, h2⟩
  have hnd : Nodup (bindL (finRange 8) (fun m => (finRange 8).map (fun t => (m, t)))) :=
    nodup_product (finRange 8) (finRange 8) (nodup_finRange 8) (nodup_finRange 8)
  have hmem0 : (m0, t0) ∈ bindL (finRange 8) (fun m => (finRange 8).map (fun t => (m, t))) :=
    mem_bindL.mpr ⟨m0, mem_finRange 8 m0, List.mem_map.mpr ⟨t0, mem_finRange 8 t0, rfl⟩⟩
  apply filter_length_eq_one_of_iff _ _ (m0, t0) hnd hmem0
  intro mt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact huniq mt

theorem gf8_line_unique_slope :
    ∀ m0 x y : Fin 8,
      ((bindL (finRange 8) (fun m => (finRange 8).map (fun t => (m, t)))).filter
        (fun mt => decide (m0 = mt.1) && decide (y = gf8Add (gf8Mul mt.1 x) mt.2))).length = 1 := by
  have hadd_inv : ∀ a b c : Fin 8, gf8Add a b = c ↔ b = gf8Add a c := by decide
  intro m0 x y
  let t0 := gf8Add (gf8Mul m0 x) y
  have hnd : Nodup (bindL (finRange 8) (fun m => (finRange 8).map (fun t => (m, t)))) :=
    nodup_product (finRange 8) (finRange 8) (nodup_finRange 8) (nodup_finRange 8)
  have hmem0 : (m0, t0) ∈ bindL (finRange 8) (fun m => (finRange 8).map (fun t => (m, t))) :=
    mem_bindL.mpr ⟨m0, mem_finRange 8 m0, List.mem_map.mpr ⟨t0, mem_finRange 8 t0, rfl⟩⟩
  apply filter_length_eq_one_of_iff _ _ (m0, t0) hnd hmem0
  intro ⟨m, t⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hm, hy⟩
    rw [← hm] at hy ⊢
    exact ⟨rfl, (hadd_inv (gf8Mul m0 x) t y).mp hy.symm⟩
  · rintro ⟨hm, ht⟩
    rw [hm, ht]
    exact ⟨rfl, ((hadd_inv (gf8Mul m0 x) t0 y).mpr rfl).symm⟩

theorem coordOf58_inj (r1 r2 : Fin 58) (h : coordOf58 r1 = coordOf58 r2) : r1 = r2 := by
  have hnd : Nodup keptCoords := nodup_filter _ _ (nodup_product _ _ (nodup_finRange 9) (nodup_finRange 8))
  have hc := nodup_get_inj keptCoords hnd (Fin.cast keptCoords_len.symm r1) (Fin.cast keptCoords_len.symm r2) h
  exact Fin.ext (congrArg Fin.val hc)

theorem mem_groupList_iff (a : Fin 9) (r : Fin 58) :
    r ∈ groupList a ↔ (coordOf58 r).1 = a := by
  unfold groupList inGroup58
  rw [List.mem_filter]
  simp [mem_finRange 58 r]

theorem mem_lineList_iff (mt : Fin 8 × Fin 8) (r : Fin 58) :
    r ∈ lineList mt ↔ inLine58 mt.1 mt.2 r = true := by
  unfold lineList
  rw [List.mem_filter]
  simp [mem_finRange 58 r]

theorem master_group_cover (r1 r2 : Fin 58) :
    (allGroups58.filter (fun gr => decide (r1 ∈ gr) && decide (r2 ∈ gr))).length =
      if (coordOf58 r1).1 = (coordOf58 r2).1 then 1 else 0 := by
  unfold allGroups58
  rw [filter_length_map]
  have hpred : (fun a : Fin 9 => decide (r1 ∈ groupList a) && decide (r2 ∈ groupList a)) =
      (fun a => decide ((coordOf58 r1).1 = a) && decide ((coordOf58 r2).1 = a)) := by
    funext a; simp only [mem_groupList_iff]
  rw [hpred]
  by_cases hsame : (coordOf58 r1).1 = (coordOf58 r2).1
  · simp only [hsame, ↓reduceIte]
    apply filter_length_eq_one_of_iff (finRange 9) _ (coordOf58 r2).1 (nodup_finRange 9) (mem_finRange 9 _)
    intro a; simp [eq_comm]
  · simp only [hsame, ↓reduceIte]
    apply filter_length_eq_zero_of_all_false
    intro a _
    cases h : (decide ((coordOf58 r1).1 = a) && decide ((coordOf58 r2).1 = a)) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd (h.1.trans h.2.symm) hsame

theorem master_line_cover (r1 r2 : Fin 58) (hne : r1 ≠ r2) :
    (allLines58.filter (fun ln => decide (r1 ∈ ln) && decide (r2 ∈ ln))).length =
      if (coordOf58 r1).1 = (coordOf58 r2).1 then 0 else 1 := by
  unfold allLines58
  rw [filter_length_map]
  have hpred : (fun mt : Fin 8 × Fin 8 => decide (r1 ∈ lineList mt) && decide (r2 ∈ lineList mt)) =
      (fun mt => inLine58Coord mt.1 mt.2 (coordOf58 r1) && inLine58Coord mt.1 mt.2 (coordOf58 r2)) := by
    funext mt; simp only [mem_lineList_iff, inLine58, Bool.decide_eq_true]
  rw [hpred]
  have hcne : coordOf58 r1 ≠ coordOf58 r2 := fun h => hne (coordOf58_inj r1 r2 h)
  rcases h1 : coordOf58 r1 with ⟨x1, y1⟩
  rcases h2 : coordOf58 r2 with ⟨x2, y2⟩
  have hne_pair : (x1, y1) ≠ (x2, y2) := by rw [← h1, ← h2]; exact hcne
  by_cases hx : x1 = x2
  · simp only [hx, ↓reduceIte]
    have hy : y1 ≠ y2 := fun hy' => hne_pair (Prod.ext hx hy')
    apply filter_length_eq_zero_of_all_false
    intro ⟨m, t⟩ _
    cases hc : (inLine58Coord m t (x2, y1) && inLine58Coord m t (x2, y2)) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true] at hc
      unfold inLine58Coord at hc
      dsimp only at hc
      split at hc
      · simp only [beq_iff_eq] at hc
        exact absurd (hc.1.trans hc.2.symm) hy
      · simp only [beq_iff_eq] at hc
        exact absurd (hc.1.trans hc.2.symm) hy
  · simp only [hx, ↓reduceIte]
    by_cases hx18 : x1.val = 8
    · have hx2lt : x2.val < 8 := by
        have := x2.isLt
        have : x2.val ≠ 8 := fun h => hx (Fin.ext (hx18.trans h.symm))
        omega
      have hrew : (fun mt : Fin 8 × Fin 8 => inLine58Coord mt.1 mt.2 (x1, y1) && inLine58Coord mt.1 mt.2 (x2, y2)) =
          (fun mt => decide (y1 = mt.1) && decide (y2 = gf8Add (gf8Mul mt.1 ⟨x2.val, hx2lt⟩) mt.2)) := by
        funext ⟨m, t⟩
        unfold inLine58Coord
        have hx2ne8 : (x2.val == 8) = false := by
          cases h : (x2.val == 8) with
          | false => rfl
          | true =>
            have h8 : x2.val = 8 := by simpa using h
            omega
        have hfin : (⟨x2.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨x2.val, hx2lt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hx2lt)
        simp only [hx18, beq_self_eq_true, ↓reduceIte, hx2ne8, Bool.false_eq_true, hfin]
        congr 1 <;> (apply Bool.eq_iff_iff.mpr; simp)
      rw [hrew]
      exact gf8_line_unique_slope y1 ⟨x2.val, hx2lt⟩ y2
    · by_cases hx28 : x2.val = 8
      · have hx1lt : x1.val < 8 := by have := x1.isLt; omega
        have hrew : (fun mt : Fin 8 × Fin 8 => inLine58Coord mt.1 mt.2 (x1, y1) && inLine58Coord mt.1 mt.2 (x2, y2)) =
            (fun mt => decide (y2 = mt.1) && decide (y1 = gf8Add (gf8Mul mt.1 ⟨x1.val, hx1lt⟩) mt.2)) := by
          funext ⟨m, t⟩
          unfold inLine58Coord
          have hx1ne8 : (x1.val == 8) = false := by
            cases h : (x1.val == 8) with
            | false => rfl
            | true =>
              have h8 : x1.val = 8 := by simpa using h
              omega
          have hfin : (⟨x1.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨x1.val, hx1lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hx1lt)
          simp only [hx28, beq_self_eq_true, ↓reduceIte, hx1ne8, Bool.false_eq_true, hfin]
          rw [Bool.and_comm]
          congr 1 <;> (apply Bool.eq_iff_iff.mpr; simp)
        rw [hrew]
        exact gf8_line_unique_slope y2 ⟨x1.val, hx1lt⟩ y1
      · have hx1lt : x1.val < 8 := by have := x1.isLt; omega
        have hx2lt : x2.val < 8 := by have := x2.isLt; omega
        have hne8 : (⟨x1.val, hx1lt⟩ : Fin 8) ≠ ⟨x2.val, hx2lt⟩ := by
          intro h
          have hv : x1.val = x2.val := congrArg (@Fin.val 8) h
          exact hx (Fin.ext hv)
        have hrew : (fun mt : Fin 8 × Fin 8 => inLine58Coord mt.1 mt.2 (x1, y1) && inLine58Coord mt.1 mt.2 (x2, y2)) =
            (fun mt => decide (y1 = gf8Add (gf8Mul mt.1 ⟨x1.val, hx1lt⟩) mt.2) &&
                       decide (y2 = gf8Add (gf8Mul mt.1 ⟨x2.val, hx2lt⟩) mt.2)) := by
          funext ⟨m, t⟩
          unfold inLine58Coord
          have hx1ne8 : (x1.val == 8) = false := by
            cases h : (x1.val == 8) with
            | false => rfl
            | true =>
              have h8 : x1.val = 8 := by simpa using h
              omega
          have hx2ne8 : (x2.val == 8) = false := by
            cases h : (x2.val == 8) with
            | false => rfl
            | true =>
              have h8 : x2.val = 8 := by simpa using h
              omega
          have hf1 : (⟨x1.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨x1.val, hx1lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hx1lt)
          have hf2 : (⟨x2.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨x2.val, hx2lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hx2lt)
          simp only [hx1ne8, hx2ne8, Bool.false_eq_true, ↓reduceIte, hf1, hf2]
          congr 1 <;> (apply Bool.eq_iff_iff.mpr; simp)
        rw [hrew]
        exact gf8_line_unique_diff_x ⟨x1.val, hx1lt⟩ ⟨x2.val, hx2lt⟩ y1 y2 hne8

-- 6f. Wilson's Fundamental Construction (WFC) assembling all 18,502 blocks on Fin 638

def enc58 (p : Fin 58 × Fin 11) : Fin 638 :=
  ⟨11 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩

def dec58 (x : Fin 638) : Fin 58 × Fin 11 :=
  (⟨x.val / 11, by have := x.isLt; omega⟩, ⟨x.val % 11, Nat.mod_lt _ (by decide)⟩)

theorem enc58_dec58 (x : Fin 638) : enc58 (dec58 x) = x := by
  apply Fin.ext; dsimp [enc58, dec58]; omega

theorem dec58_enc58 (p : Fin 58 × Fin 11) : dec58 (enc58 p) = p := by
  rcases p with ⟨r, t⟩; have _ := r.isLt; have _ := t.isLt
  apply Prod.ext <;> apply Fin.ext <;> (dsimp [enc58, dec58]; omega)

theorem enc58_inj (p q : Fin 58 × Fin 11) (h : enc58 p = enc58 q) : p = q := by
  have := congrArg dec58 h; rw [dec58_enc58, dec58_enc58] at this; exact this

theorem enc58_mod11 (p : Fin 58 × Fin 11) : (enc58 p).val % 11 = p.2.val := by
  dsimp [enc58]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

def liftPt (piece : List (Fin 58)) (p : Fin piece.length × Fin 11) : Fin 58 × Fin 11 :=
  (piece.get p.1, p.2)

def liftBlocks (piece : List (Fin 58)) (localB : List (List (Fin piece.length × Fin 11))) :
    List (List (Fin 58 × Fin 11)) :=
  localB.map fun b => b.map (liftPt piece)

theorem liftPt_inj (piece : List (Fin 58)) (hnd : Nodup piece)
    (p q : Fin piece.length × Fin 11) (h : liftPt piece p = liftPt piece q) : p = q :=
  Prod.ext (nodup_get_inj piece hnd p.1 q.1 (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem piece_mem_iff_exists_get (piece : List (Fin 58)) (r : Fin 58) :
    r ∈ piece ↔ ∃ i : Fin piece.length, piece.get i = r := by
  induction piece with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨i, _⟩; exact absurd i.isLt (Nat.not_lt_zero _)
  | cons a t ih =>
    constructor
    · intro h
      cases h with
      | head _ => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      | tail _ ht =>
        rcases ih.mp ht with ⟨⟨i, hi⟩, hget⟩
        exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, hget⟩
    · rintro ⟨⟨i, hi⟩, hget⟩
      cases i with
      | zero => cases hget; exact List.Mem.head _
      | succ i' => exact List.Mem.tail _ (ih.mpr ⟨⟨i', Nat.lt_of_succ_lt_succ hi⟩, hget⟩)

theorem liftBlocks_pair_count_fill (piece : List (Fin 58)) (hnd : Nodup piece)
    (localB : List (List (Fin piece.length × Fin 11))) (hfill : IsLocalFill piece.length localB)
    (x y : Fin 58 × Fin 11) (hxy : x ≠ y) :
    ((liftBlocks piece localB).filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      if x.1 ∈ piece ∧ y.1 ∈ piece ∧ x.2 ≠ y.2 then 1 else 0 := by
  unfold liftBlocks
  rw [filter_length_map]
  have hinj := liftPt_inj piece hnd
  by_cases hmem : x.1 ∈ piece ∧ y.1 ∈ piece
  · rcases (piece_mem_iff_exists_get piece x.1).mp hmem.1 with ⟨ix, hix⟩
    rcases (piece_mem_iff_exists_get piece y.1).mp hmem.2 with ⟨iy, hiy⟩
    have hx_eq : liftPt piece (ix, x.2) = x := Prod.ext hix rfl
    have hy_eq : liftPt piece (iy, y.2) = y := Prod.ext hiy rfl
    have hixiy : (ix, x.2) ≠ (iy, y.2) := fun h => hxy (by rw [← hx_eq, ← hy_eq, h])
    have hrew : (fun b : List (Fin piece.length × Fin 11) =>
        decide (x ∈ b.map (liftPt piece)) && decide (y ∈ b.map (liftPt piece))) =
        (fun b => decide ((ix, x.2) ∈ b) && decide ((iy, y.2) ∈ b)) := by
      funext b
      have h1 : (x ∈ b.map (liftPt piece)) ↔ ((ix, x.2) ∈ b) := by
        rw [← hx_eq]; exact mem_map_iff_of_inj hinj
      have h2 : (y ∈ b.map (liftPt piece)) ↔ ((iy, y.2) ∈ b) := by
        rw [← hy_eq]; exact mem_map_iff_of_inj hinj
      simp only [h1, h2]
    rw [hrew, hfill.2.2 (ix, x.2) (iy, y.2) hixiy]
    by_cases ht : x.2 = y.2 <;> simp [hmem, ht]
  · have hzero : ∀ l : List (List (Fin piece.length × Fin 11)),
        (l.filter (fun b => decide (x ∈ b.map (liftPt piece)) && decide (y ∈ b.map (liftPt piece)))).length = 0 := by
      intro l
      apply filter_length_eq_zero_of_all_false
      intro b _
      cases h : (decide (x ∈ b.map (liftPt piece)) && decide (y ∈ b.map (liftPt piece))) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases List.mem_map.mp h.1 with ⟨p, _, hp⟩
        rcases List.mem_map.mp h.2 with ⟨q, _, hq⟩
        have h1 : x.1 ∈ piece := (piece_mem_iff_exists_get piece x.1).mpr ⟨p.1, congrArg Prod.fst hp⟩
        have h2 : y.1 ∈ piece := (piece_mem_iff_exists_get piece y.1).mpr ⟨q.1, congrArg Prod.fst hq⟩
        exact absurd ⟨h1, h2⟩ hmem
    rw [hzero localB]
    have hnot : ¬ (x.1 ∈ piece ∧ y.1 ∈ piece ∧ x.2 ≠ y.2) := fun ⟨h1, h2, _⟩ => hmem ⟨h1, h2⟩
    simp [hnot]

theorem liftBlocks_pair_count_grid (piece : List (Fin 58)) (hnd : Nodup piece)
    (localB : List (List (Fin piece.length × Fin 11))) (hgrid : IsLocalGrid piece.length localB)
    (x y : Fin 58 × Fin 11) (hxy : x ≠ y) :
    ((liftBlocks piece localB).filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      if x.1 ∈ piece ∧ y.1 ∈ piece ∧ x.1 ≠ y.1 ∧ x.2 ≠ y.2 then 1 else 0 := by
  unfold liftBlocks
  rw [filter_length_map]
  have hinj := liftPt_inj piece hnd
  by_cases hmem : x.1 ∈ piece ∧ y.1 ∈ piece
  · rcases (piece_mem_iff_exists_get piece x.1).mp hmem.1 with ⟨ix, hix⟩
    rcases (piece_mem_iff_exists_get piece y.1).mp hmem.2 with ⟨iy, hiy⟩
    have hx_eq : liftPt piece (ix, x.2) = x := Prod.ext hix rfl
    have hy_eq : liftPt piece (iy, y.2) = y := Prod.ext hiy rfl
    have hixiy : (ix, x.2) ≠ (iy, y.2) := fun h => hxy (by rw [← hx_eq, ← hy_eq, h])
    have hrew : (fun b : List (Fin piece.length × Fin 11) =>
        decide (x ∈ b.map (liftPt piece)) && decide (y ∈ b.map (liftPt piece))) =
        (fun b => decide ((ix, x.2) ∈ b) && decide ((iy, y.2) ∈ b)) := by
      funext b
      have h1 : (x ∈ b.map (liftPt piece)) ↔ ((ix, x.2) ∈ b) := by
        rw [← hx_eq]; exact mem_map_iff_of_inj hinj
      have h2 : (y ∈ b.map (liftPt piece)) ↔ ((iy, y.2) ∈ b) := by
        rw [← hy_eq]; exact mem_map_iff_of_inj hinj
      simp only [h1, h2]
    rw [hrew, hgrid.2.2 (ix, x.2) (iy, y.2) hixiy]
    have hix_iff : ix ≠ iy ↔ x.1 ≠ y.1 := by
      constructor
      · intro h hxy1; exact h (nodup_get_inj piece hnd ix iy (hix.trans (hxy1.trans hiy.symm)))
      · intro h hixy; exact h (hix.symm.trans ((congrArg piece.get hixy).trans hiy))
    by_cases hr : x.1 = y.1 <;> by_cases ht : x.2 = y.2 <;> simp [hmem, hr, ht, hix_iff]
  · have hzero : ∀ l : List (List (Fin piece.length × Fin 11)),
        (l.filter (fun b => decide (x ∈ b.map (liftPt piece)) && decide (y ∈ b.map (liftPt piece)))).length = 0 := by
      intro l
      apply filter_length_eq_zero_of_all_false
      intro b _
      cases h : (decide (x ∈ b.map (liftPt piece)) && decide (y ∈ b.map (liftPt piece))) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases List.mem_map.mp h.1 with ⟨p, _, hp⟩
        rcases List.mem_map.mp h.2 with ⟨q, _, hq⟩
        have h1 : x.1 ∈ piece := (piece_mem_iff_exists_get piece x.1).mpr ⟨p.1, congrArg Prod.fst hp⟩
        have h2 : y.1 ∈ piece := (piece_mem_iff_exists_get piece y.1).mpr ⟨q.1, congrArg Prod.fst hq⟩
        exact absurd ⟨h1, h2⟩ hmem
    rw [hzero localB]
    have hnot : ¬ (x.1 ∈ piece ∧ y.1 ∈ piece ∧ x.1 ≠ y.1 ∧ x.2 ≠ y.2) := fun ⟨h1, h2, _⟩ => hmem ⟨h1, h2⟩
    simp [hnot]

def fillFor (n : Nat) : List (List (Fin n × Fin 11)) :=
  match n with
  | 6 => fill6Blocks
  | 8 => fill8Blocks
  | _ => []

def gridFor (n : Nat) : List (List (Fin n × Fin 11)) :=
  match n with
  | 5 => grid5Blocks
  | 7 => grid7Blocks
  | 9 => grid9Blocks
  | _ => []

theorem valid_fillFor (n : Nat) (hn : n = 6 ∨ n = 8) : IsLocalFill n (fillFor n) := by
  rcases hn with rfl | rfl
  · exact valid_fill6
  · exact valid_fill8

theorem valid_gridFor (n : Nat) (hn : n = 5 ∨ n = 7 ∨ n = 9) : IsLocalGrid n (gridFor n) := by
  rcases hn with rfl | rfl | rfl
  · exact valid_grid5
  · exact valid_grid7
  · exact valid_grid9

def blocks58Pairs : List (List (Fin 58 × Fin 11)) :=
  bindL allGroups58 (fun gr => liftBlocks gr (fillFor gr.length)) ++
  bindL allLines58 (fun ln => liftBlocks ln (gridFor ln.length))

def blocks58 : List (List (Fin 638)) :=
  blocks58Pairs.map (fun b => b.map enc58)

theorem groups58_sizes : allGroups58.all (fun gr => gr.length == 6 || gr.length == 8) = true := by
  decide

theorem lines58_sizes :
    allLines58.all (fun ln => ln.length == 5 || ln.length == 7 || ln.length == 9) = true := by
  decide

theorem blocks58_count_check :
    ((allGroups58.map (fun gr => 11 * gr.length * gr.length / 2)).foldr (· + ·) 0) +
    ((allLines58.map (fun ln => ln.length * (ln.length - 1) * 11 / 2)).foldr (· + ·) 0) =
    11 * 58 * 58 / 2 := by
  decide

theorem sum_indicator_eq_filter_length {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun a => if p a = true then 1 else 0)).foldr (· + ·) 0 = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map, List.foldr, List.filter]
    cases p a <;> simp [ih, Nat.add_comm]

theorem valid_5gdd_58 : Is5GDD 58 blocks58 := by
  have hgr_nd : ∀ gr ∈ allGroups58, Nodup gr := by
    intro gr hgr
    rcases List.mem_map.mp hgr with ⟨a, _, rfl⟩
    exact nodup_filter _ _ (nodup_finRange 58)
  have hln_nd : ∀ ln ∈ allLines58, Nodup ln := by
    intro ln hln
    rcases List.mem_map.mp hln with ⟨mt, _, rfl⟩
    exact nodup_filter _ _ (nodup_finRange 58)
  have hgr_sz : ∀ gr ∈ allGroups58, gr.length = 6 ∨ gr.length = 8 := by
    intro gr hgr
    have h := List.all_eq_true.mp groups58_sizes gr hgr
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact h
  have hln_sz : ∀ ln ∈ allLines58, ln.length = 5 ∨ ln.length = 7 ∨ ln.length = 9 := by
    intro ln hln
    have h := List.all_eq_true.mp lines58_sizes ln hln
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h5 | h7) | h9
    · exact Or.inl h5
    · exact Or.inr (Or.inl h7)
    · exact Or.inr (Or.inr h9)
  refine ⟨?_, ?_, ?_⟩
  · -- Block count = 18502
    unfold blocks58 blocks58Pairs
    rw [List.length_map, List.length_append, length_bindL, length_bindL]
    have h1 : ∀ gr ∈ allGroups58, (liftBlocks gr (fillFor gr.length)).length = 11 * gr.length * gr.length / 2 := by
      intro gr hgr
      unfold liftBlocks
      rw [List.length_map]
      exact (valid_fillFor gr.length (hgr_sz gr hgr)).1
    have h2 : ∀ ln ∈ allLines58, (liftBlocks ln (gridFor ln.length)).length = ln.length * (ln.length - 1) * 11 / 2 := by
      intro ln hln
      unfold liftBlocks
      rw [List.length_map]
      exact (valid_gridFor ln.length (hln_sz ln hln)).1
    rw [foldr_add_eq_sum _ _ _ h1, foldr_add_eq_sum _ _ _ h2]
    exact blocks58_count_check
  · -- Every block has length 5 and Nodup
    intro blk hblk
    unfold blocks58 blocks58Pairs at hblk
    rcases List.mem_map.mp hblk with ⟨b', hb', rfl⟩
    rcases List.mem_append.mp hb' with h1 | h2
    · rcases mem_bindL.mp h1 with ⟨gr, hgr, hb⟩
      unfold liftBlocks at hb
      rcases List.mem_map.mp hb with ⟨lb, hlb, rfl⟩
      have ⟨hl, hnd⟩ := (valid_fillFor gr.length (hgr_sz gr hgr)).2.1 lb hlb
      exact ⟨by simp [hl], nodup_map_of_inj enc58_inj (nodup_map_of_inj (liftPt_inj gr (hgr_nd gr hgr)) hnd)⟩
    · rcases mem_bindL.mp h2 with ⟨ln, hln, hb⟩
      unfold liftBlocks at hb
      rcases List.mem_map.mp hb with ⟨lb, hlb, rfl⟩
      have ⟨hl, hnd⟩ := (valid_gridFor ln.length (hln_sz ln hln)).2.1 lb hlb
      exact ⟨by simp [hl], nodup_map_of_inj enc58_inj (nodup_map_of_inj (liftPt_inj ln (hln_nd ln hln)) hnd)⟩
  · -- Exhaustive pair coverage on all 638 points
    intro x y hxy
    let px := dec58 x; let py := dec58 y
    have hpx : enc58 px = x := enc58_dec58 x
    have hpy : enc58 py = y := enc58_dec58 y
    have hpxpy : px ≠ py := fun h => hxy (by rw [← hpx, ← hpy, h])
    have hmod_iff : x.val % 11 = y.val % 11 ↔ px.2 = py.2 := by
      rw [← hpx, ← hpy, enc58_mod11, enc58_mod11]
      exact ⟨Fin.ext, congrArg Fin.val⟩
    unfold blocks58 blocks58Pairs
    rw [filter_length_map]
    have hfilt : (fun b : List (Fin 58 × Fin 11) =>
        decide (x ∈ b.map enc58) && decide (y ∈ b.map enc58)) =
        (fun b => decide (px ∈ b) && decide (py ∈ b)) := by
      funext b; rw [← hpx, ← hpy]; simp only [mem_map_iff_of_inj enc58_inj]
    rw [hfilt, List.filter_append, List.length_append, filter_bindL, length_bindL, filter_bindL, length_bindL]
    have hsum_gr :
        (allGroups58.map (fun gr =>
          ((liftBlocks gr (fillFor gr.length)).filter
            (fun b => decide (px ∈ b) && decide (py ∈ b))).length)).foldr (· + ·) 0 =
        if px.2 = py.2 then 0
        else (allGroups58.filter (fun gr => decide (px.1 ∈ gr) && decide (py.1 ∈ gr))).length := by
      have hterm : ∀ gr ∈ allGroups58,
          ((liftBlocks gr (fillFor gr.length)).filter
            (fun b => decide (px ∈ b) && decide (py ∈ b))).length =
          if px.2 = py.2 then 0
          else if (decide (px.1 ∈ gr) && decide (py.1 ∈ gr)) = true then 1 else 0 := by
        intro gr hgr
        rw [liftBlocks_pair_count_fill gr (hgr_nd gr hgr) (fillFor gr.length)
              (valid_fillFor gr.length (hgr_sz gr hgr)) px py hpxpy]
        by_cases ht : px.2 = py.2 <;> simp [ht]
      rw [foldr_add_eq_sum _ _ _ hterm]
      by_cases ht : px.2 = py.2
      · simp only [ht, ↓reduceIte, foldr_add_const, Nat.mul_zero]
      · simp only [ht, ↓reduceIte]
        exact sum_indicator_eq_filter_length allGroups58 (fun gr => decide (px.1 ∈ gr) && decide (py.1 ∈ gr))
    have hsum_ln :
        (allLines58.map (fun ln =>
          ((liftBlocks ln (gridFor ln.length)).filter
            (fun b => decide (px ∈ b) && decide (py ∈ b))).length)).foldr (· + ·) 0 =
        if px.1 = py.1 ∨ px.2 = py.2 then 0
        else (allLines58.filter (fun ln => decide (px.1 ∈ ln) && decide (py.1 ∈ ln))).length := by
      have hterm : ∀ ln ∈ allLines58,
          ((liftBlocks ln (gridFor ln.length)).filter
            (fun b => decide (px ∈ b) && decide (py ∈ b))).length =
          if px.1 = py.1 ∨ px.2 = py.2 then 0
          else if (decide (px.1 ∈ ln) && decide (py.1 ∈ ln)) = true then 1 else 0 := by
        intro ln hln
        rw [liftBlocks_pair_count_grid ln (hln_nd ln hln) (gridFor ln.length)
              (valid_gridFor ln.length (hln_sz ln hln)) px py hpxpy]
        by_cases hr : px.1 = py.1 <;> by_cases ht : px.2 = py.2 <;> simp [hr, ht]
      rw [foldr_add_eq_sum _ _ _ hterm]
      by_cases hor : px.1 = py.1 ∨ px.2 = py.2
      · simp only [hor, ↓reduceIte, foldr_add_const, Nat.mul_zero]
      · simp only [hor, ↓reduceIte]
        exact sum_indicator_eq_filter_length allLines58 (fun ln => decide (px.1 ∈ ln) && decide (py.1 ∈ ln))
    rw [hsum_gr, hsum_ln]
    by_cases ht : px.2 = py.2
    · have h11 : x.val % 11 = y.val % 11 := hmod_iff.mpr ht
      simp [ht, h11]
    · have h11 : x.val % 11 ≠ y.val % 11 := fun h => ht (hmod_iff.mp h)
      by_cases hr : px.1 = py.1
      · simp only [ht, hr, true_or, ↓reduceIte, Nat.add_zero, h11]
        rw [master_group_cover py.1 py.1]
        simp
      · simp only [ht, hr, or_self, ↓reduceIte, h11]
        rw [master_group_cover px.1 py.1, master_line_cover px.1 py.1 hr]
        by_cases hgrp : (coordOf58 px.1).1 = (coordOf58 py.1).1 <;> simp [hgrp]

theorem exists_5gdd_58 : ∃ B : List (List (Fin 638)), Is5GDD 58 B := ⟨blocks58, valid_5gdd_58⟩

#print axioms exists_5gdd_58

end GeminiVerify
