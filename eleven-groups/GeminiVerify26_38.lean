/-
  GeminiVerify26_38.lean — Independent, pure-kernel Lean 4.9.0 verification
  of index-1 5-GDDs of types 26^11 and 38^11.

  Built from scratch directly from the mathematical definitions in
  REFLECTED.md + 26.txt and BINARY.md + 38.txt.
  ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `sorry`, ZERO external imports.
-/

set_option maxRecDepth 8192

namespace GeminiVerify26_38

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
-- 2. Elementary List Lemmas & O(N log N) Pure-Kernel Merge Sort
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

theorem filter_filter_len {α : Type} (l : List α) (p q : α → Bool) :
    ((l.filter p).filter q).length = (l.filter (fun a => p a && q a)).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter]
    cases p a with
    | false => exact ih
    | true =>
      simp only [List.filter, Bool.true_and]
      cases q a with
      | false => exact ih
      | true => simp only [List.length_cons, ih]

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
      exact hxxs ((Prod.mk.inj heq).1 ▸ hx2)

theorem nodup_bindL_indexed {α β : Type} (l : List α) (f : α → List β)
    (hl : Nodup l) (hf : ∀ a ∈ l, Nodup (f a)) :
    Nodup (bindL l (fun a => (f a).map (fun b => (a, b)))) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    rcases hl with ⟨hxxs, hndxs⟩
    simp only [bindL]
    apply nodup_append
    · exact nodup_map_of_inj (fun a b h => (Prod.mk.inj h).2) (hf x (List.Mem.head xs))
    · exact ih hndxs (fun a ha => hf a (List.Mem.tail x ha))
    · intro p1 hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨q1, _, rfl⟩
      rcases mem_bindL.mp hp2 with ⟨x2, hx2, hq2⟩
      rcases List.mem_map.mp hq2 with ⟨q2, _, heq⟩
      exact hxxs ((Prod.mk.inj heq).1 ▸ hx2)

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
-- 3. Modular Arithmetic & Pure-Boolean 1-Bit / 4-Bit XOR Algebra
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

theorem addMod_eq_of_subMod_eq (n : Nat) (a b t x y : Fin n)
    (hx : addMod n a t = x) (hdiff : subMod n b a = subMod n y x) :
    addMod n b t = y := by
  have h1 : subMod n (addMod n b t) x = subMod n y x := by
    calc subMod n (addMod n b t) x
        = subMod n (addMod n b t) (addMod n a t) := by rw [hx]
      _ = subMod n b a := subMod_addMod_eq n a b t
      _ = subMod n y x := hdiff
  have h2 := addMod_subMod_eq n x (addMod n b t)
  have h3 := addMod_subMod_eq n x y
  rw [← h2, h1, h3]

-- Pure Bool XOR (zero omega, instant case-splitting!)
def bxor (a b : Bool) : Bool := Bool.xor a b
theorem bxor_inv (a b : Bool) : bxor a (bxor b a) = b := by cases a <;> cases b <;> rfl
theorem bxor_solve (a t b : Bool) (h : bxor a t = b) : t = bxor b a := by
  cases a <;> cases t <;> cases b <;> cases h <;> rfl
theorem bxor_cancel_left (a b t : Bool) (h : bxor a t = bxor b t) : a = b := by
  cases a <;> cases b <;> cases t <;> cases h <;> rfl
theorem bxor_shift (a b t : Bool) : bxor (bxor b t) (bxor a t) = bxor b a := by
  cases a <;> cases b <;> cases t <;> rfl
theorem bxor_eq_of_diff (a b t x y : Bool) (hx : bxor a t = x) (hd : bxor b a = bxor y x) :
    bxor b t = y := by
  cases a <;> cases b <;> cases t <;> cases x <;> cases y <;> cases hx <;> cases hd <;> rfl

-- 4-bit vector over GF(2): zero division, zero omega!
structure Vec4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving DecidableEq

def Vec4.xor (u v : Vec4) : Vec4 :=
  ⟨bxor u.b0 v.b0, bxor u.b1 v.b1, bxor u.b2 v.b2, bxor u.b3 v.b3⟩

def Vec4.toNat (u : Vec4) : Nat :=
  (if u.b0 then 1 else 0) + (if u.b1 then 2 else 0) +
  (if u.b2 then 4 else 0) + (if u.b3 then 8 else 0)

def Vec4.ofNat (n : Nat) : Vec4 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1⟩

theorem Vec4.toNat_lt (u : Vec4) : u.toNat < 16 := by
  rcases u with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem Vec4.toNat_inj (u v : Vec4) (h : u.toNat = v.toNat) : u = v := by
  rcases u with ⟨a0, a1, a2, a3⟩
  rcases v with ⟨c0, c1, c2, c3⟩
  unfold Vec4.toNat at h
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
  first | rfl | cases h

theorem Vec4.ofNat_toNat (u : Vec4) : Vec4.ofNat u.toNat = u := by
  rcases u with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem Vec4.toNat_ofNat (n : Nat) (hn : n < 16) : (Vec4.ofNat n).toNat = n := by
  match n, hn with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | _ + 16, hn => omega

theorem Vec4.xor_inv (a b : Vec4) : a.xor (b.xor a) = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp only [Vec4.xor, bxor_inv]

theorem Vec4.xor_solve (a t b : Vec4) (h : a.xor t = b) : t = b.xor a := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases t with ⟨t0, t1, t2, t3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  dsimp only [Vec4.xor] at h ⊢
  injection h with h0 h1 h2 h3
  rw [bxor_solve _ _ _ h0, bxor_solve _ _ _ h1, bxor_solve _ _ _ h2, bxor_solve _ _ _ h3]

theorem Vec4.xor_cancel_left (a b t : Vec4) (h : a.xor t = b.xor t) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩; rcases t with ⟨t0, t1, t2, t3⟩
  dsimp only [Vec4.xor] at h
  injection h with h0 h1 h2 h3
  rw [bxor_cancel_left _ _ _ h0, bxor_cancel_left _ _ _ h1,
      bxor_cancel_left _ _ _ h2, bxor_cancel_left _ _ _ h3]

theorem Vec4.xor_shift (a b t : Vec4) : (b.xor t).xor (a.xor t) = b.xor a := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩; rcases t with ⟨t0, t1, t2, t3⟩
  simp only [Vec4.xor, bxor_shift]

theorem Vec4.xor_eq_of_diff (a b t x y : Vec4) (hx : a.xor t = x) (hd : b.xor a = y.xor x) :
    b.xor t = y := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  rcases t with ⟨t0, t1, t2, t3⟩; rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  dsimp only [Vec4.xor] at hx hd ⊢
  injection hx with hx0 hx1 hx2 hx3
  injection hd with hd0 hd1 hd2 hd3
  rw [bxor_eq_of_diff _ _ _ _ _ hx0 hd0, bxor_eq_of_diff _ _ _ _ _ hx1 hd1,
      bxor_eq_of_diff _ _ _ _ _ hx2 hd2, bxor_eq_of_diff _ _ _ _ _ hx3 hd3]

def allBool : List Bool := [false, true]
theorem nodup_allBool : Nodup allBool := by simp [allBool, Nodup]
theorem mem_allBool (b : Bool) : b ∈ allBool := by cases b <;> decide

def allVec4 : List Vec4 := (finRange 16).map (fun x => Vec4.ofNat x.val)
theorem length_allVec4 : allVec4.length = 16 := rfl
theorem mem_allVec4 (v : Vec4) : v ∈ allVec4 := by
  unfold allVec4
  refine List.mem_map.mpr ⟨⟨v.toNat, v.toNat_lt⟩, mem_finRange 16 _, v.ofNat_toNat⟩
theorem nodup_allVec4 : Nodup allVec4 := by
  unfold allVec4
  apply nodup_map_of_inj _ (nodup_finRange 16)
  intro a b h
  have h1 := congrArg Vec4.toNat h
  rw [Vec4.toNat_ofNat a.val a.isLt, Vec4.toNat_ofNat b.val b.isLt] at h1
  exact Fin.ext h1

def boolToNat (b : Bool) : Nat := if b then 1 else 0
theorem boolToNat_lt (b : Bool) : boolToNat b < 2 := by cases b <;> decide
theorem boolToNat_inj (a b : Bool) (h : boolToNat a = boolToNat b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

-- ============================================================================
-- 4. General Cyclic-Shift Difference Theorem on `Fin L × Fin M`
-- ============================================================================

def shiftBlockCyc {L M : Nat} (b : List (Fin L × Fin M)) (t : Fin M) :
    List (Fin L × Fin M) :=
  b.map (fun p => (p.1, addMod M p.2 t))

def diffKeyCyc {L M : Nat} (p q : Fin L × Fin M) : Nat :=
  M * (L * p.1.val + q.1.val) + (subMod M q.2 p.2).val

def blockDiffKeysCyc {L M : Nat} (b : List (Fin L × Fin M)) : List Nat :=
  (orderedPairs b).filter (fun pq => decide (pq.1 ≠ pq.2)) |>.map (fun pq => diffKeyCyc pq.1 pq.2)

def allDiffKeysCyc {L M : Nat} (starters : List (List (Fin L × Fin M))) : List Nat :=
  bindL starters blockDiffKeysCyc

def genBlocksCyc {L M : Nat} (starters : List (List (Fin L × Fin M))) :
    List (List (Fin L × Fin M)) :=
  bindL starters (fun b => (finRange M).map (shiftBlockCyc b))

theorem shiftBlockCyc_pair_count {L M : Nat} (b : List (Fin L × Fin M))
    (hnd : Nodup b) (x y : Fin L × Fin M) (hxy : x ≠ y) :
    ((finRange M).filter (fun t =>
        decide (x ∈ shiftBlockCyc b t) && decide (y ∈ shiftBlockCyc b t))).length =
      countNat (blockDiffKeysCyc b) (diffKeyCyc x y) := by
  have hshift_inj : ∀ (t : Fin M) (p q : Fin L × Fin M),
      (p.1, addMod M p.2 t) = (q.1, addMod M q.2 t) → p = q := by
    intro t p q h
    exact Prod.ext (Prod.mk.inj h).1 (addMod_cancel_left M p.2 q.2 t (Prod.mk.inj h).2)
  have hmem_shift : ∀ (t : Fin M) (z : Fin L × Fin M),
      z ∈ shiftBlockCyc b t ↔ ∃ p ∈ b, p.1 = z.1 ∧ addMod M p.2 t = z.2 := by
    intro t z
    unfold shiftBlockCyc
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨p, hp, heq⟩
      cases z
      exact ⟨p, hp, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    · rintro ⟨p, hp, h1, h2⟩
      apply List.mem_map.mpr
      refine ⟨p, hp, ?_⟩
      cases z; dsimp at h1 h2; rw [h1, h2]
  have huniq : ∀ (t : Fin M) (z : Fin L × Fin M) (p1 p2 : Fin L × Fin M),
      p1.1 = z.1 → addMod M p1.2 t = z.2 → p2.1 = z.1 → addMod M p2.2 t = z.2 → p1 = p2 := by
    intro t z p1 p2 h1 h2 h3 h4
    apply hshift_inj t p1 p2
    cases z; dsimp at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  have hstep1 : countNat (blockDiffKeysCyc b) (diffKeyCyc x y) =
      ((orderedPairs b).filter (fun pq =>
        decide (pq.1 ≠ pq.2) && (diffKeyCyc pq.1 pq.2 == diffKeyCyc x y))).length := by
    unfold countNat blockDiffKeysCyc
    rw [filter_length_map, filter_filter_len]
  rw [hstep1]
  have hkey_decode : ∀ (p q : Fin L × Fin M),
      diffKeyCyc p q = diffKeyCyc x y →
      p.1 = x.1 ∧ q.1 = y.1 ∧ subMod M q.2 p.2 = subMod M y.2 x.2 := by
    intro p q hk
    unfold diffKeyCyc at hk
    have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.isLt
    have hLpos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
    have hq1 := (subMod M q.2 p.2).isLt
    have hq2 := (subMod M y.2 x.2).isLt
    have hq1' := q.1.isLt; have hy1 := y.1.isLt
    have hrem : (subMod M q.2 p.2).val = (subMod M y.2 x.2).val := by
      have hm1 := congrArg (· % M) hk
      dsimp only at hm1
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at hm1
      exact hm1
    have hdiv : L * p.1.val + q.1.val = L * x.1.val + y.1.val := by
      have hd1 := congrArg (· / M) hk
      dsimp only at hd1
      rw [Nat.mul_add_div hMpos, Nat.mul_add_div hMpos,
          Nat.div_eq_of_lt hq1, Nat.div_eq_of_lt hq2, Nat.add_zero, Nat.add_zero] at hd1
      exact hd1
    have hq_eq : q.1.val = y.1.val := by
      have hm2 := congrArg (· % L) hdiv
      dsimp only at hm2
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hq1', Nat.mod_eq_of_lt hy1] at hm2
      exact hm2
    have hp_eq : p.1.val = x.1.val := by
      have hd2 := congrArg (· / L) hdiv
      dsimp only at hd2
      rw [Nat.mul_add_div hLpos, Nat.mul_add_div hLpos,
          Nat.div_eq_of_lt hq1', Nat.div_eq_of_lt hy1, Nat.add_zero, Nat.add_zero] at hd2
      exact hd2
    exact ⟨Fin.ext hp_eq, Fin.ext hq_eq, Fin.ext hrem⟩
  let findPt : Fin M → Fin L × Fin M → Fin L × Fin M := fun t z =>
    match b.find? (fun p => decide (p.1 = z.1) && decide (addMod M p.2 t = z.2)) with
    | some p => p
    | none => z
  have hfind : ∀ (t : Fin M) (z : Fin L × Fin M),
      z ∈ shiftBlockCyc b t →
      findPt t z ∈ b ∧ (findPt t z).1 = z.1 ∧ addMod M (findPt t z).2 t = z.2 := by
    intro t z hz
    rcases (hmem_shift t z).mp hz with ⟨p0, hp0, h1, h2⟩
    let pred : Fin L × Fin M → Bool := fun p => decide (p.1 = z.1) && decide (addMod M p.2 t = z.2)
    have hpred : pred p0 = true := by dsimp only [pred]; simp [h1, h2]
    have hsome : ∀ (l : List (Fin L × Fin M)) (f : Fin L × Fin M → Bool),
        (∃ w ∈ l, f w = true) → ∃ r, l.find? f = some r ∧ r ∈ l ∧ f r = true := by
      intro l f
      induction l with
      | nil => rintro ⟨w, hw, _⟩; cases hw
      | cons a tl ih =>
        rintro ⟨w, hw, hfw⟩
        unfold List.find?
        cases hfa : f a with
        | true => exact ⟨a, rfl, List.Mem.head tl, hfa⟩
        | false =>
          cases hw with
          | head _ => rw [hfa] at hfw; cases hfw
          | tail _ hwt =>
            rcases ih ⟨w, hwt, hfw⟩ with ⟨r, hr, hrm, hfr⟩
            exact ⟨r, hr, List.Mem.tail a hrm, hfr⟩
    rcases hsome b pred ⟨p0, hp0, hpred⟩ with ⟨r, hrf, hrm, hfr⟩
    dsimp only [findPt]
    change (match b.find? pred with | some p => p | none => z) ∈ b ∧
           (match b.find? pred with | some p => p | none => z).1 = z.1 ∧
           addMod M (match b.find? pred with | some p => p | none => z).2 t = z.2
    rw [hrf]
    dsimp only [pred] at hfr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
    exact ⟨hrm, hfr.1, hfr.2⟩
  let φ : Fin M → (Fin L × Fin M) × (Fin L × Fin M) := fun t => (findPt t x, findPt t y)
  let ψ : (Fin L × Fin M) × (Fin L × Fin M) → Fin M := fun pq => subMod M x.2 pq.1.2
  apply filter_length_bijection (finRange M) (orderedPairs b)
    (fun t => decide (x ∈ shiftBlockCyc b t) && decide (y ∈ shiftBlockCyc b t))
    (fun pq => decide (pq.1 ≠ pq.2) && (diffKeyCyc pq.1 pq.2 == diffKeyCyc x y))
    (nodup_finRange M) (nodup_orderedPairs hnd) φ ψ
  · intro t _ ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have ⟨hpx, hpx1, hpx2⟩ := hfind t x ht.1
    have ⟨hpy, hpy1, hpy2⟩ := hfind t y ht.2
    refine ⟨mem_orderedPairs.mpr ⟨hpx, hpy⟩, ?_⟩
    have hne : findPt t x ≠ findPt t y := by
      intro heq
      have hx1 : x.1 = y.1 := by rw [← hpx1, heq, hpy1]
      have hx2 : x.2 = y.2 := by rw [← hpx2, heq, hpy2]
      exact hxy (Prod.ext hx1 hx2)
    have hdk : diffKeyCyc (findPt t x) (findPt t y) = diffKeyCyc x y := by
      unfold diffKeyCyc
      rw [hpx1, hpy1]
      have hd : subMod M (findPt t y).2 (findPt t x).2 = subMod M y.2 x.2 := by
        rw [← hpx2, ← hpy2, subMod_addMod_eq]
      rw [hd]
    simp [hne, hdk]
  · intro pq hpq hq
    rcases mem_orderedPairs.mp hpq with ⟨hp, hq_mem⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
    have ⟨hp1, hq1, hdiff⟩ := hkey_decode pq.1 pq.2 hq.2
    refine ⟨mem_finRange M (ψ pq), ?_⟩
    have hx_add : addMod M pq.1.2 (ψ pq) = x.2 := addMod_subMod_eq M pq.1.2 x.2
    have hy_add : addMod M pq.2.2 (ψ pq) = y.2 :=
      addMod_eq_of_subMod_eq M pq.1.2 pq.2.2 (ψ pq) x.2 y.2 hx_add hdiff
    have hx_in : x ∈ shiftBlockCyc b (ψ pq) := (hmem_shift _ x).mpr ⟨pq.1, hp, hp1, hx_add⟩
    have hy_in : y ∈ shiftBlockCyc b (ψ pq) := (hmem_shift _ y).mpr ⟨pq.2, hq_mem, hq1, hy_add⟩
    simp [hx_in, hy_in]
  · intro t _ ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have ⟨_, _, hpx2⟩ := hfind t x ht.1
    exact (subMod_eq_of_addMod_eq M (findPt t x).2 t x.2 hpx2).symm
  · intro pq hpq hq
    rcases mem_orderedPairs.mp hpq with ⟨hp, hq_mem⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
    have ⟨hp1, hq1, hdiff⟩ := hkey_decode pq.1 pq.2 hq.2
    have hx_add : addMod M pq.1.2 (ψ pq) = x.2 := addMod_subMod_eq M pq.1.2 x.2
    have hy_add : addMod M pq.2.2 (ψ pq) = y.2 :=
      addMod_eq_of_subMod_eq M pq.1.2 pq.2.2 (ψ pq) x.2 y.2 hx_add hdiff
    have hx_in : x ∈ shiftBlockCyc b (ψ pq) := (hmem_shift _ x).mpr ⟨pq.1, hp, hp1, hx_add⟩
    have hy_in : y ∈ shiftBlockCyc b (ψ pq) := (hmem_shift _ y).mpr ⟨pq.2, hq_mem, hq1, hy_add⟩
    have ⟨_, hfx1, hfx2⟩ := hfind (ψ pq) x hx_in
    have ⟨_, hfy1, hfy2⟩ := hfind (ψ pq) y hy_in
    have h1 := huniq (ψ pq) x (findPt (ψ pq) x) pq.1 hfx1 hfx2 hp1 hx_add
    have h2 := huniq (ψ pq) y (findPt (ψ pq) y) pq.2 hfy1 hfy2 hq1 hy_add
    exact Prod.ext h1 h2

theorem genBlocksCyc_pair_count {L M : Nat} (starters : List (List (Fin L × Fin M)))
    (hnd : ∀ b ∈ starters, Nodup b) (x y : Fin L × Fin M) (hxy : x ≠ y) :
    ((genBlocksCyc starters).filter (fun blk =>
        decide (x ∈ blk) && decide (y ∈ blk))).length =
      countNat (allDiffKeysCyc starters) (diffKeyCyc x y) := by
  induction starters with
  | nil => rfl
  | cons b bs ih =>
    have h1 : genBlocksCyc (b :: bs) = (finRange M).map (shiftBlockCyc b) ++ genBlocksCyc bs := rfl
    have h2 : allDiffKeysCyc (b :: bs) = blockDiffKeysCyc b ++ allDiffKeysCyc bs := rfl
    rw [h1, h2, List.filter_append, List.length_append, countNat_append, filter_length_map]
    rw [shiftBlockCyc_pair_count b (hnd b (List.Mem.head bs)) x y hxy]
    rw [ih (fun s hs => hnd s (List.Mem.tail b hs))]

-- ============================================================================
-- 5. Part A: Pure-Kernel Proof of `exists_5gdd_26`
-- ============================================================================

-- Exact 15 rows from `26.txt`
def seeds26 : List (List Nat) := [
  [78, 57, 91, 81, 143],
  [0, 45, 214, 246, 212],
  [0, 111, 284, 162, 260],
  [0, 2, 257, 234, 221],
  [0, 250, 186, 243, 180],
  [0, 216, 188, 278, 283],
  [0, 223, 241, 152, 203],
  [0, 163, 237, 190, 153],
  [0, 107, 160, 168, 177],
  [0, 39, 236, 265, 277],
  [0, 9, 181, 200, 249],
  [0, 211, 215, 261, 276],
  [0, 52, 144, 244, 245],
  [0, 217, 233, 247, 273],
  [0, 57, 202, 227, 285]
]

def decode26 (n : Nat) : Fin 2 × Fin 143 :=
  (⟨(n / 143) % 2, Nat.mod_lt _ (by omega)⟩, ⟨n % 143, Nat.mod_lt _ (by omega)⟩)

def encode26 (p : Fin 2 × Fin 143) : Fin 286 :=
  ⟨143 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩

theorem encode26_inj (p q : Fin 2 × Fin 143) (h : encode26 p = encode26 q) : p = q := by
  have hv := congrArg Fin.val h
  dsimp [encode26] at hv
  exact Prod.ext (Fin.ext (by have := p.1.isLt; have := p.2.isLt; have := q.1.isLt; have := q.2.isLt; omega))
                 (Fin.ext (by have := p.1.isLt; have := p.2.isLt; have := q.1.isLt; have := q.2.isLt; omega))

def reflect26 (p : Fin 2 × Fin 143) : Fin 2 × Fin 143 :=
  (⟨1 - p.1.val, by have := p.1.isLt; omega⟩, ⟨(12 * p.2.val) % 143, Nat.mod_lt _ (by omega)⟩)

def starters26 : List (List (Fin 2 × Fin 143)) :=
  let base := seeds26.map (fun r => r.map decode26)
  base ++ (base.drop 4).map (fun r => r.map reflect26)

def targetKeys26 : List Nat :=
  (ascRangeAux 0 572).filter (fun k => decide ((k % 143) % 11 ≠ 0))

theorem targetKeys26_nodup : Nodup targetKeys26 :=
  nodup_filter _ _ (nodup_ascRangeAux 0 572)

theorem starters26_len : starters26.length = 26 := rfl

theorem starters26_valid :
    starters26.all (fun b => decide (b.length = 5) && isNodup b) = true := rfl

-- Pure kernel O(N log N) multiset equality on 520 difference keys (NO native_decide!)
theorem sorted_keys26_eq :
    msortFuel 11 (allDiffKeysCyc starters26) = targetKeys26 := by
  have h : (msortFuel 11 (allDiffKeysCyc starters26) == targetKeys26) = true := by decide
  simpa using h

def blocks26 : List (List (Fin 286)) :=
  (genBlocksCyc starters26).map (fun b => b.map encode26)

theorem blocks26_is_5gdd : Is5GDD 26 blocks26 := by
  have hst_prop : ∀ b ∈ starters26, b.length = 5 ∧ Nodup b := by
    intro b hb
    have hall := List.all_eq_true.mp starters26_valid b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨hall.1, nodup_of_isNodup b hall.2⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold blocks26 genBlocksCyc
    rw [List.length_map, length_bindL]
    have hconst : ∀ b ∈ starters26, ((finRange 143).map (shiftBlockCyc b)).length = 143 := by
      intro b _; rw [List.length_map, length_finRange]
    rw [foldr_add_eq_sum starters26 _ (fun _ => 143) hconst, foldr_add_const, starters26_len]
  · intro blk hblk
    rcases List.mem_map.mp hblk with ⟨b', hb', rfl⟩
    rcases mem_bindL.mp hb' with ⟨s, hs, ht⟩
    rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
    have ⟨hlen, hnd⟩ := hst_prop s hs
    refine ⟨by simp [shiftBlockCyc, hlen], ?_⟩
    apply nodup_map_of_inj encode26_inj
    apply nodup_map_of_inj _ hnd
    intro p q h
    exact Prod.ext (Prod.mk.inj h).1 (addMod_cancel_left 143 p.2 q.2 t (Prod.mk.inj h).2)
  · intro x y hxy
    let px : Fin 2 × Fin 143 := ⟨⟨x.val / 143, by have := x.isLt; omega⟩,
                                  ⟨x.val % 143, Nat.mod_lt _ (by omega)⟩⟩
    let py : Fin 2 × Fin 143 := ⟨⟨y.val / 143, by have := y.isLt; omega⟩,
                                  ⟨y.val % 143, Nat.mod_lt _ (by omega)⟩⟩
    have hpx : encode26 px = x := Fin.ext (by dsimp [encode26, px]; omega)
    have hpy : encode26 py = y := Fin.ext (by dsimp [encode26, py]; omega)
    have hpxy : px ≠ py := fun h => hxy (by rw [← hpx, ← hpy, h])
    unfold blocks26
    rw [filter_length_map]
    have hpred : (fun b : List (Fin 2 × Fin 143) =>
        decide (x ∈ b.map encode26) && decide (y ∈ b.map encode26)) =
        (fun b => decide (px ∈ b) && decide (py ∈ b)) := by
      funext b
      rw [← hpx, ← hpy]
      simp only [mem_map_iff_of_inj encode26_inj]
    rw [hpred, genBlocksCyc_pair_count starters26 (fun s hs => (hst_prop s hs).2) px py hpxy]
    rw [← countNat_msortFuel 11 (allDiffKeysCyc starters26) (diffKeyCyc px py)]
    rw [sorted_keys26_eq, countNat_of_nodup targetKeys26_nodup]
    have hk_lt : diffKeyCyc px py < 572 := by
      unfold diffKeyCyc
      have h1 := px.1.isLt; have h2 := py.1.isLt; have h3 := (subMod 143 py.2 px.2).isLt
      omega
    have hk_mod : diffKeyCyc px py % 143 = (subMod 143 py.2 px.2).val := by
      unfold diffKeyCyc
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (subMod 143 py.2 px.2).isLt]
    have hsub_mod11 : (subMod 143 py.2 px.2).val % 11 = 0 ↔ x.val % 11 = y.val % 11 := by
      show ((y.val % 143 + 143 - x.val % 143) % 143) % 11 = 0 ↔ x.val % 11 = y.val % 11
      omega
    have hmem_tgt : diffKeyCyc px py ∈ targetKeys26 ↔ x.val % 11 ≠ y.val % 11 := by
      unfold targetKeys26
      rw [List.mem_filter, mem_ascRangeAux, decide_eq_true_eq, hk_mod]
      constructor
      · rintro ⟨_, hne⟩ heq
        exact hne (hsub_mod11.mpr heq)
      · intro hne
        exact ⟨⟨Nat.zero_le _, hk_lt⟩, fun h0 => hne (hsub_mod11.mp h0)⟩
    by_cases hteam : x.val % 11 = y.val % 11
    · have hnm : diffKeyCyc px py ∉ targetKeys26 := fun hm => (hmem_tgt.mp hm) hteam
      simp [hteam, hnm]
    · have hm : diffKeyCyc px py ∈ targetKeys26 := hmem_tgt.mpr hteam
      simp [hteam, hm]

theorem exists_5gdd_26 : ∃ B : List (List (Fin (11 * 26))), Is5GDD 26 B :=
  ⟨blocks26, blocks26_is_5gdd⟩

-- ============================================================================
-- 6. Part B: Pure-Kernel Proof of `exists_5gdd_38`
-- ============================================================================

-- Exact 6 rows from `38.txt` (-1 encoded as -1 : Int)
def seeds38 : List (List Int) := [
  [46, 141, 171, 295, 111],
  [35, 134, 172, 296, 97],
  [0, 310, 60, 144, 123],
  [-1, 32, 329, 148, 244],
  [-1, 32, 330, 147, 242],
  [-1, 32, 231, 153, 344]
]

-- Six-row fill base starters from BINARY.md
def fillBase38 : List (List (Nat × Nat)) := [
  [(0, 0), (1, 10), (1, 3), (5, 8), (5, 7)],
  [(0, 0), (2, 4), (4, 10), (4, 5), (4, 1)],
  [(0, 0), (2, 2), (4, 7), (4, 6), (5, 3)]
]

inductive Pt38 where
  | ord : Fin 11 → Bool → Vec4 → Pt38
  | ext : Fin 3 → Bool → Fin 11 → Pt38
  deriving DecidableEq

def encode38 : Pt38 → Fin 418
  | Pt38.ord t p v =>
      ⟨11 * (16 * boolToNat p + v.toNat) + t.val,
       by have := t.isLt; have := boolToNat_lt p; have := v.toNat_lt; omega⟩
  | Pt38.ext h p t =>
      ⟨11 * (32 + 2 * h.val + boolToNat p) + t.val,
       by have := h.isLt; have := boolToNat_lt p; have := t.isLt; omega⟩

def decode38Fin (x : Fin 418) : Pt38 :=
  if hlt : x.val / 11 < 32 then
    Pt38.ord ⟨x.val % 11, Nat.mod_lt _ (by omega)⟩
             ((x.val / 11) / 16 == 1)
             (Vec4.ofNat ((x.val / 11) % 16))
  else
    Pt38.ext ⟨(x.val / 11 - 32) / 2, by have := x.isLt; omega⟩
             ((x.val / 11 - 32) % 2 == 1)
             ⟨x.val % 11, Nat.mod_lt _ (by omega)⟩

theorem encode38_decode38Fin (x : Fin 418) : encode38 (decode38Fin x) = x := by
  apply Fin.ext
  dsimp only [decode38Fin]
  split
  · rename_i hlt
    dsimp only [encode38]
    have hv : (Vec4.ofNat ((x.val / 11) % 16)).toNat = (x.val / 11) % 16 :=
      Vec4.toNat_ofNat _ (Nat.mod_lt _ (by omega))
    rw [hv]
    have hb : boolToNat ((x.val / 11) / 16 == 1) = (x.val / 11) / 16 := by
      unfold boolToNat
      have hdiv : (x.val / 11) / 16 < 2 := by omega
      cases hq : (x.val / 11) / 16 with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ _ => omega
    rw [hb]; have := x.isLt; omega
  · rename_i hge
    dsimp only [encode38]
    have hb : boolToNat ((x.val / 11 - 32) % 2 == 1) = (x.val / 11 - 32) % 2 := by
      unfold boolToNat
      have hm : (x.val / 11 - 32) % 2 < 2 := Nat.mod_lt _ (by omega)
      cases hq : (x.val / 11 - 32) % 2 with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ _ => omega
    rw [hb]; have := x.isLt; omega

theorem decode38Fin_encode38 (p : Pt38) : decode38Fin (encode38 p) = p := by
  cases p with
  | ord t p v =>
    dsimp only [decode38Fin, encode38]
    have ht := t.isLt; have hp := boolToNat_lt p; have hv := v.toNat_lt
    have hrow : (11 * (16 * boolToNat p + v.toNat) + t.val) / 11 = 16 * boolToNat p + v.toNat := by omega
    have hlt : (11 * (16 * boolToNat p + v.toNat) + t.val) / 11 < 32 := by omega
    rw [dif_pos hlt]
    congr 1
    · exact Fin.ext (by dsimp only; omega)
    · rw [hrow]
      cases p
      · simp only [boolToNat, ite_false]
        have hdiv : (16 * 0 + v.toNat) / 16 = 0 := by omega
        rw [hdiv]; rfl
      · simp only [boolToNat, ite_true]
        have hdiv1 : (16 * 1 + v.toNat) / 16 = 1 := by omega
        rw [hdiv1]; rfl
    · rw [hrow]
      have hmod : (16 * boolToNat p + v.toNat) % 16 = v.toNat := by omega
      rw [hmod, Vec4.ofNat_toNat]
  | ext h p t =>
    dsimp only [decode38Fin, encode38]
    have hh := h.isLt; have hp := boolToNat_lt p; have ht := t.isLt
    have hrow : (11 * (32 + 2 * h.val + boolToNat p) + t.val) / 11 = 32 + 2 * h.val + boolToNat p := by omega
    have hge : ¬((11 * (32 + 2 * h.val + boolToNat p) + t.val) / 11 < 32) := by omega
    rw [dif_neg hge]
    congr 1
    · exact Fin.ext (by dsimp only; rw [hrow]; omega)
    · rw [hrow]
      cases p
      · simp only [boolToNat, ite_false]
        have hm : (32 + 2 * h.val + 0 - 32) % 2 = 0 := by omega
        rw [hm]; rfl
      · simp only [boolToNat, ite_true]
        have hm : (32 + 2 * h.val + 1 - 32) % 2 = 1 := by omega
        rw [hm]; rfl
    · exact Fin.ext (by dsimp only; omega)

theorem encode38_inj (p q : Pt38) (h : encode38 p = encode38 q) : p = q := by
  have h1 := congrArg decode38Fin h
  rw [decode38Fin_encode38, decode38Fin_encode38] at h1
  exact h1

def team38 : Pt38 → Fin 11
  | Pt38.ord t _ _ => t
  | Pt38.ext _ _ t => t

theorem encode38_mod11 (p : Pt38) : (encode38 p).val % 11 = (team38 p).val := by
  cases p with
  | ord t p v => dsimp [encode38, team38]; have := t.isLt; omega
  | ext h p t => dsimp [encode38, team38]; have := t.isLt; omega

-- Parity-extended left cyclic rotation R on Vec4
def rotR (v : Vec4) : Vec4 :=
  ⟨bxor (bxor v.b0 v.b1) (bxor v.b2 v.b3), v.b0, v.b1, v.b2⟩

def applyS38 : Pt38 → Pt38
  | Pt38.ord t p v => Pt38.ord ⟨(4 * t.val) % 11, Nat.mod_lt _ (by omega)⟩ p (rotR v)
  | Pt38.ext h p t => Pt38.ext h p ⟨(4 * t.val) % 11, Nat.mod_lt _ (by omega)⟩

def applySPow (k : Nat) (row : List Pt38) : List Pt38 :=
  match k with
  | 0 => row
  | k' + 1 => applySPow k' (row.map applyS38)

def decodeSeedToken38 (rowIdx : Nat) (tok : Int) : Pt38 :=
  if tok < 0 then
    Pt38.ext ⟨(rowIdx - 3) % 3, Nat.mod_lt _ (by omega)⟩ false ⟨0, by omega⟩
  else
    let n := tok.toNat
    Pt38.ord ⟨(n / 32) % 11, Nat.mod_lt _ (by omega)⟩
             ((n / 16) % 2 == 1)
             (Vec4.ofNat (n % 16))

def decodedSeeds38 : List (List Pt38) :=
  (seeds38.enum).map (fun (idx, row) => row.map (decodeSeedToken38 idx))

def mainStarters38 : List (List Pt38) :=
  (decodedSeeds38.take 2) ++
  bindL (decodedSeeds38.drop 2) (fun r => [0, 1, 2, 3, 4].map (fun k => applySPow k r))

abbrev G38 := Fin 11 × Bool × Vec4

def allG38 : List G38 :=
  bindL (finRange 11) (fun a =>
    bindL allBool (fun b =>
      allVec4.map (fun c => (a, b, c))))

theorem length_allG38 : allG38.length = 352 := by
  unfold allG38
  rw [length_bindL]
  have h1 : ∀ a ∈ finRange 11,
      (bindL allBool (fun b => allVec4.map (fun c => (a, b, c)))).length = 32 := by
    intro a _
    rw [length_bindL]
    have h2 : ∀ b ∈ allBool, (allVec4.map (fun c => (a, b, c))).length = 16 := by
      intro b _; rw [List.length_map, length_allVec4]
    rw [foldr_add_eq_sum _ _ (fun _ => 16) h2, foldr_add_const]; rfl
  rw [foldr_add_eq_sum _ _ (fun _ => 32) h1, foldr_add_const, length_finRange]

theorem mem_allG38 (g : G38) : g ∈ allG38 := by
  rcases g with ⟨a, b, c⟩
  unfold allG38
  exact mem_bindL.mpr ⟨a, mem_finRange 11 a,
    mem_bindL.mpr ⟨b, mem_allBool b,
      List.mem_map.mpr ⟨c, mem_allVec4 c, rfl⟩⟩⟩

theorem nodup_allG38 : Nodup allG38 := by
  unfold allG38
  have hinner : ∀ a ∈ finRange 11,
      Nodup (bindL allBool (fun b => allVec4.map (fun c => (b, c)))) := by
    intro a _
    exact nodup_product allBool allVec4 nodup_allBool nodup_allVec4
  have heq : bindL (finRange 11) (fun a =>
      bindL allBool (fun b => allVec4.map (fun c => (a, b, c)))) =
      bindL (finRange 11) (fun a =>
        (bindL allBool (fun b => allVec4.map (fun c => (b, c)))).map (fun bc => (a, bc))) := rfl
  rw [heq]
  exact nodup_bindL_indexed (finRange 11) _ (nodup_finRange 11) hinner

def act38 (g : G38) : Pt38 → Pt38
  | Pt38.ord t p v => Pt38.ord (addMod 11 t g.1) (bxor p g.2.1) (v.xor g.2.2)
  | Pt38.ext h p t => Pt38.ext h (bxor p g.2.1) (addMod 11 t g.1)

theorem act38_inj (g : G38) (x y : Pt38) (h : act38 g x = act38 g y) : x = y := by
  cases x with
  | ord t1 p1 v1 =>
    cases y with
    | ord t2 p2 v2 =>
      dsimp [act38] at h
      injection h with ht hp hv
      rw [addMod_cancel_left 11 t1 t2 g.1 ht, bxor_cancel_left p1 p2 g.2.1 hp,
          Vec4.xor_cancel_left v1 v2 g.2.2 hv]
    | ext _ _ _ => cases h
  | ext h1 p1 t1 =>
    cases y with
    | ord _ _ _ => cases h
    | ext h2 p2 t2 =>
      dsimp [act38] at h
      injection h with hh hp ht
      rw [hh, bxor_cancel_left p1 p2 g.2.1 hp, addMod_cancel_left 11 t1 t2 g.1 ht]

def shiftBlockMain38 (b : List Pt38) (g : G38) : List Pt38 :=
  b.map (act38 g)

def genBlocksMain38 (starters : List (List Pt38)) : List (List Pt38) :=
  bindL starters (fun b => allG38.map (shiftBlockMain38 b))

-- 6a. Main blocks: at most 1 extra point per starter => 0 hits on any (ext, ext) pair
def isExt38 : Pt38 → Bool
  | Pt38.ord _ _ _ => false
  | Pt38.ext _ _ _ => true

theorem act38_isExt (g : G38) (p : Pt38) : isExt38 (act38 g p) = isExt38 p := by
  cases p <;> rfl

theorem no_two_ext_of_count_le1 (b : List Pt38) (hle : (b.filter isExt38).length ≤ 1)
    (x y : Pt38) (hxy : x ≠ y) (hx : isExt38 x = true) (hy : isExt38 y = true)
    (hxb : x ∈ b) (hyb : y ∈ b) : False := by
  induction b with
  | nil => cases hxb
  | cons a tl ih =>
    simp only [List.filter] at hle
    cases ha : isExt38 a with
    | false =>
      rw [ha] at hle
      cases hxb with
      | head _ => rw [hx] at ha; cases ha
      | tail _ hx' =>
        cases hyb with
        | head _ => rw [hy] at ha; cases ha
        | tail _ hy' => exact ih hle hx' hy'
    | true =>
      rw [ha, List.length_cons] at hle
      have hzero : (tl.filter isExt38).length = 0 := by omega
      have hnone : ∀ z ∈ tl, isExt38 z = false := by
        intro z hz
        cases hfz : isExt38 z with
        | false => rfl
        | true =>
          have hmem : z ∈ tl.filter isExt38 := List.mem_filter.mpr ⟨hz, hfz⟩
          cases hfl : tl.filter isExt38 with
          | nil => rw [hfl] at hmem; cases hmem
          | cons _ _ => rw [hfl, List.length_cons] at hzero; omega
      cases hxb with
      | head _ =>
        cases hyb with
        | head _ => exact hxy rfl
        | tail _ hy' => rw [hnone y hy'] at hy; cases hy
      | tail _ hx' => rw [hnone x hx'] at hx; cases hx

-- 6b. Ordinary-ordinary pair count under G38
def ordKey (t1 : Fin 11) (p1 : Bool) (v1 : Vec4)
           (t2 : Fin 11) (p2 : Bool) (v2 : Vec4) : Nat :=
  ((subMod 11 t2 t1).val * 2 + boolToNat (bxor p2 p1)) * 16 + (v2.xor v1).toNat

def ordPairKeyOpt : Pt38 × Pt38 → Option Nat
  | (Pt38.ord t1 p1 v1, Pt38.ord t2 p2 v2) =>
      if decide (Pt38.ord t1 p1 v1 ≠ Pt38.ord t2 p2 v2) then
        some (ordKey t1 p1 v1 t2 p2 v2)
      else none
  | _ => none

def blockOrdKeys (b : List Pt38) : List Nat :=
  (orderedPairs b).filterMap ordPairKeyOpt

def allOrdKeys38 (starters : List (List Pt38)) : List Nat :=
  bindL starters blockOrdKeys

theorem countNat_filterMap_eq {α : Type} (l : List α) (f : α → Option Nat) (k : Nat) :
    countNat (l.filterMap f) k = (l.filter (fun a => f a == some k)).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    unfold countNat at ih ⊢
    simp only [List.filterMap, List.filter]
    cases f a with
    | none =>
      have h0 : (none == some k) = false := rfl
      rw [h0]; exact ih
    | some v =>
      have h1 : (some v == some k) = (v == k) := rfl
      rw [h1]
      simp only [List.filter]
      cases v == k with
      | false => exact ih
      | true => simp only [List.length_cons, ih]

theorem shiftBlockMain38_ord_count (b : List Pt38) (hnd : Nodup b)
    (tx ty : Fin 11) (px py : Bool) (vx vy : Vec4)
    (hxy : Pt38.ord tx px vx ≠ Pt38.ord ty py vy) :
    (allG38.filter (fun g =>
        decide (Pt38.ord tx px vx ∈ shiftBlockMain38 b g) &&
        decide (Pt38.ord ty py vy ∈ shiftBlockMain38 b g))).length =
      countNat (blockOrdKeys b) (ordKey tx px vx ty py vy) := by
  have hmem : ∀ (g : G38) (z : Pt38), z ∈ shiftBlockMain38 b g ↔ ∃ p ∈ b, act38 g p = z := by
    intro g z; unfold shiftBlockMain38; exact List.mem_map
  have hdec_ord : ∀ (t1 t2 : Fin 11) (p1 p2 : Bool) (v1 v2 : Vec4),
      ordKey t1 p1 v1 t2 p2 v2 = ordKey tx px vx ty py vy →
      subMod 11 t2 t1 = subMod 11 ty tx ∧ bxor p2 p1 = bxor py px ∧ v2.xor v1 = vy.xor vx := by
    intro t1 t2 p1 p2 v1 v2 hk
    unfold ordKey at hk
    have _ := (subMod 11 t2 t1).isLt; have _ := (subMod 11 ty tx).isLt
    have _ := boolToNat_lt (bxor p2 p1); have _ := boolToNat_lt (bxor py px)
    have _ := (v2.xor v1).toNat_lt; have _ := (vy.xor vx).toNat_lt
    exact ⟨Fin.ext (by omega), boolToNat_inj _ _ (by omega), Vec4.toNat_inj _ _ (by omega)⟩
  let findPt : G38 → Pt38 → Pt38 := fun g z =>
    match b.find? (fun p => decide (act38 g p = z)) with
    | some p => p
    | none => z
  have hfind : ∀ (g : G38) (z : Pt38), z ∈ shiftBlockMain38 b g →
      findPt g z ∈ b ∧ act38 g (findPt g z) = z := by
    intro g z hz
    rcases (hmem g z).mp hz with ⟨p0, hp0, heq0⟩
    have hsome : ∀ (l : List Pt38) (f : Pt38 → Bool),
        (∃ w ∈ l, f w = true) → ∃ r, l.find? f = some r ∧ r ∈ l ∧ f r = true := by
      intro l f
      induction l with
      | nil => rintro ⟨w, hw, _⟩; cases hw
      | cons a tl ih =>
        rintro ⟨w, hw, hfw⟩
        unfold List.find?
        cases hfa : f a with
        | true => exact ⟨a, rfl, List.Mem.head tl, hfa⟩
        | false =>
          cases hw with
          | head _ => rw [hfa] at hfw; cases hfw
          | tail _ hwt =>
            rcases ih ⟨w, hwt, hfw⟩ with ⟨r, hr, hrm, hfr⟩
            exact ⟨r, hr, List.Mem.tail a hrm, hfr⟩
    rcases hsome b (fun p => decide (act38 g p = z)) ⟨p0, hp0, by simp [heq0]⟩ with ⟨r, hrf, hrm, hfr⟩
    dsimp only [findPt]
    rw [hrf]
    exact ⟨hrm, of_decide_eq_true hfr⟩
  let φ : G38 → Pt38 × Pt38 := fun g => (findPt g (Pt38.ord tx px vx), findPt g (Pt38.ord ty py vy))
  let ψ : Pt38 × Pt38 → G38 := fun pq =>
    match pq.1 with
    | Pt38.ord tp pp vp => (subMod 11 tx tp, bxor px pp, vx.xor vp)
    | Pt38.ext _ _ _ => (⟨0, by omega⟩, false, ⟨false, false, false, false⟩)
  unfold blockOrdKeys
  rw [countNat_filterMap_eq]
  apply filter_length_bijection allG38 (orderedPairs b)
    (fun g => decide (Pt38.ord tx px vx ∈ shiftBlockMain38 b g) &&
              decide (Pt38.ord ty py vy ∈ shiftBlockMain38 b g))
    (fun pq => ordPairKeyOpt pq == some (ordKey tx px vx ty py vy))
    nodup_allG38 (nodup_orderedPairs hnd) φ ψ
  · intro g _ hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    have ⟨hpx_m, hpx_a⟩ := hfind g (Pt38.ord tx px vx) hg.1
    have ⟨hpy_m, hpy_a⟩ := hfind g (Pt38.ord ty py vy) hg.2
    refine ⟨mem_orderedPairs.mpr ⟨hpx_m, hpy_m⟩, ?_⟩
    cases hp1 : findPt g (Pt38.ord tx px vx) with
    | ext _ _ _ => rw [hp1] at hpx_a; cases hpx_a
    | ord t1 p1 v1 =>
      cases hp2 : findPt g (Pt38.ord ty py vy) with
      | ext _ _ _ => rw [hp2] at hpy_a; cases hpy_a
      | ord t2 p2 v2 =>
        rw [hp1] at hpx_a; rw [hp2] at hpy_a
        dsimp [act38] at hpx_a hpy_a
        injection hpx_a with ht1 hp1' hv1
        injection hpy_a with ht2 hp2' hv2
        have hne : Pt38.ord t1 p1 v1 ≠ Pt38.ord t2 p2 v2 := by
          intro h
          injection h with ht hp hv
          apply hxy
          rw [← ht1, ← hp1', ← hv1, ht, hp, hv, ht2, hp2', hv2]
        have hkeq : ordKey t1 p1 v1 t2 p2 v2 = ordKey tx px vx ty py vy := by
          unfold ordKey
          rw [← ht1, ← ht2, subMod_addMod_eq, ← hp1', ← hp2', bxor_shift,
              ← hv1, ← hv2, Vec4.xor_shift]
        change (ordPairKeyOpt (findPt g (Pt38.ord tx px vx), findPt g (Pt38.ord ty py vy)) == some _) = true
        rw [hp1, hp2]
        simp [ordPairKeyOpt, hne, hkeq]
  · rintro ⟨p1', p2'⟩ hpq hq
    rcases mem_orderedPairs.mp hpq with ⟨hp_m, hq_m⟩
    cases p1' with
    | ext _ _ _ => simp [ordPairKeyOpt] at hq
    | ord t1 p1 v1 =>
      cases p2' with
      | ext _ _ _ => simp [ordPairKeyOpt] at hq
      | ord t2 p2 v2 =>
        simp only [ordPairKeyOpt] at hq
        by_cases hne : Pt38.ord t1 p1 v1 ≠ Pt38.ord t2 p2 v2
        · simp only [if_pos (decide_eq_true hne), beq_iff_eq, Option.some.injEq] at hq
          have ⟨hdt, hdp, hdv⟩ := hdec_ord t1 t2 p1 p2 v1 v2 hq
          refine ⟨mem_allG38 _, ?_⟩
          have hact1 : act38 (ψ (Pt38.ord t1 p1 v1, Pt38.ord t2 p2 v2)) (Pt38.ord t1 p1 v1) = Pt38.ord tx px vx := by
            dsimp [ψ, act38]
            rw [addMod_subMod_eq, bxor_inv, Vec4.xor_inv]
          have hact2 : act38 (ψ (Pt38.ord t1 p1 v1, Pt38.ord t2 p2 v2)) (Pt38.ord t2 p2 v2) = Pt38.ord ty py vy := by
            dsimp [ψ, act38]
            rw [addMod_eq_of_subMod_eq 11 t1 t2 (subMod 11 tx t1) tx ty (addMod_subMod_eq 11 t1 tx) hdt]
            rw [bxor_eq_of_diff p1 p2 (bxor px p1) px py (bxor_inv p1 px) hdp]
            rw [Vec4.xor_eq_of_diff v1 v2 (vx.xor v1) vx vy (Vec4.xor_inv v1 vx) hdv]
          have hx_in : Pt38.ord tx px vx ∈ shiftBlockMain38 b (ψ (Pt38.ord t1 p1 v1, Pt38.ord t2 p2 v2)) :=
            (hmem _ _).mpr ⟨Pt38.ord t1 p1 v1, hp_m, hact1⟩
          have hy_in : Pt38.ord ty py vy ∈ shiftBlockMain38 b (ψ (Pt38.ord t1 p1 v1, Pt38.ord t2 p2 v2)) :=
            (hmem _ _).mpr ⟨Pt38.ord t2 p2 v2, hq_m, hact2⟩
          simp [hx_in, hy_in]
        · simp [hne] at hq
  · intro g _ hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    have ⟨_, hpx_a⟩ := hfind g (Pt38.ord tx px vx) hg.1
    dsimp [φ, ψ]
    cases hp1 : findPt g (Pt38.ord tx px vx) with
    | ext _ _ _ => rw [hp1] at hpx_a; cases hpx_a
    | ord t1 p1 v1 =>
      rw [hp1] at hpx_a; dsimp [act38] at hpx_a
      injection hpx_a with ht1 hp1' hv1
      rcases g with ⟨a, b0, c⟩
      exact Prod.ext (subMod_eq_of_addMod_eq 11 t1 a tx ht1).symm
        (Prod.ext (bxor_solve p1 b0 px hp1').symm (Vec4.xor_solve v1 c vx hv1).symm)
  · rintro ⟨p1', p2'⟩ hpq hq
    rcases mem_orderedPairs.mp hpq with ⟨hp_m, hq_m⟩
    cases p1' with
    | ext _ _ _ => simp [ordPairKeyOpt] at hq
    | ord t1 p1 v1 =>
      cases p2' with
      | ext _ _ _ => simp [ordPairKeyOpt] at hq
      | ord t2 p2 v2 =>
        simp only [ordPairKeyOpt] at hq
        by_cases hne : Pt38.ord t1 p1 v1 ≠ Pt38.ord t2 p2 v2
        · simp only [if_pos (decide_eq_true hne), beq_iff_eq, Option.some.injEq] at hq
          have ⟨hdt, hdp, hdv⟩ := hdec_ord t1 t2 p1 p2 v1 v2 hq
          let g0 := ψ (Pt38.ord t1 p1 v1, Pt38.ord t2 p2 v2)
          have hact1 : act38 g0 (Pt38.ord t1 p1 v1) = Pt38.ord tx px vx := by
            dsimp [g0, ψ, act38]
            rw [addMod_subMod_eq, bxor_inv, Vec4.xor_inv]
          have hact2 : act38 g0 (Pt38.ord t2 p2 v2) = Pt38.ord ty py vy := by
            dsimp [g0, ψ, act38]
            rw [addMod_eq_of_subMod_eq 11 t1 t2 (subMod 11 tx t1) tx ty (addMod_subMod_eq 11 t1 tx) hdt]
            rw [bxor_eq_of_diff p1 p2 (bxor px p1) px py (bxor_inv p1 px) hdp]
            rw [Vec4.xor_eq_of_diff v1 v2 (vx.xor v1) vx vy (Vec4.xor_inv v1 vx) hdv]
          have ⟨_, hf1⟩ := hfind g0 (Pt38.ord tx px vx) ((hmem _ _).mpr ⟨Pt38.ord t1 p1 v1, hp_m, hact1⟩)
          have ⟨_, hf2⟩ := hfind g0 (Pt38.ord ty py vy) ((hmem _ _).mpr ⟨Pt38.ord t2 p2 v2, hq_m, hact2⟩)
          exact Prod.ext (act38_inj g0 _ _ (hf1.trans hact1.symm))
                         (act38_inj g0 _ _ (hf2.trans hact2.symm))
        · simp [hne] at hq

theorem genBlocksMain38_ord_count (starters : List (List Pt38))
    (hnd : ∀ b ∈ starters, Nodup b)
    (tx ty : Fin 11) (px py : Bool) (vx vy : Vec4)
    (hxy : Pt38.ord tx px vx ≠ Pt38.ord ty py vy) :
    ((genBlocksMain38 starters).filter (fun blk =>
        decide (Pt38.ord tx px vx ∈ blk) && decide (Pt38.ord ty py vy ∈ blk))).length =
      countNat (allOrdKeys38 starters) (ordKey tx px vx ty py vy) := by
  induction starters with
  | nil => rfl
  | cons b bs ih =>
    have h1 : genBlocksMain38 (b :: bs) = allG38.map (shiftBlockMain38 b) ++ genBlocksMain38 bs := rfl
    have h2 : allOrdKeys38 (b :: bs) = blockOrdKeys b ++ allOrdKeys38 bs := rfl
    rw [h1, h2, List.filter_append, List.length_append, countNat_append, filter_length_map]
    rw [shiftBlockMain38_ord_count b (hnd b (List.Mem.head bs)) tx ty px py vx vy hxy]
    rw [ih (fun s hs => hnd s (List.Mem.tail b hs))]

-- 6c. Mixed (ordinary, extra) pair count under G38
def mixKey (tOrd : Fin 11) (pOrd : Bool) (hExt : Fin 3) (pExt : Bool) (tExt : Fin 11) : Nat :=
  ((subMod 11 tExt tOrd).val * 3 + hExt.val) * 2 + boolToNat (bxor pExt pOrd)

def mixPairKeyOpt : Pt38 × Pt38 → Option Nat
  | (Pt38.ord to po _, Pt38.ext he pe te) => some (mixKey to po he pe te)
  | _ => none

def blockMixKeys (b : List Pt38) : List Nat :=
  (orderedPairs b).filterMap mixPairKeyOpt

def allMixKeys38 (starters : List (List Pt38)) : List Nat :=
  bindL starters blockMixKeys

theorem shiftBlockMain38_mix_count (b : List Pt38) (hnd : Nodup b)
    (tx : Fin 11) (px : Bool) (vx : Vec4)
    (hy : Fin 3) (py : Bool) (ty : Fin 11) :
    (allG38.filter (fun g =>
        decide (Pt38.ord tx px vx ∈ shiftBlockMain38 b g) &&
        decide (Pt38.ext hy py ty ∈ shiftBlockMain38 b g))).length =
      countNat (blockMixKeys b) (mixKey tx px hy py ty) := by
  have hmem : ∀ (g : G38) (z : Pt38), z ∈ shiftBlockMain38 b g ↔ ∃ p ∈ b, act38 g p = z := by
    intro g z; unfold shiftBlockMain38; exact List.mem_map
  have hdec_mix : ∀ (t1 : Fin 11) (p1 : Bool) (h2 : Fin 3) (p2 : Bool) (t2 : Fin 11),
      mixKey t1 p1 h2 p2 t2 = mixKey tx px hy py ty →
      subMod 11 t2 t1 = subMod 11 ty tx ∧ h2 = hy ∧ bxor p2 p1 = bxor py px := by
    intro t1 p1 h2 p2 t2 hk
    unfold mixKey at hk
    have _ := (subMod 11 t2 t1).isLt; have _ := (subMod 11 ty tx).isLt
    have _ := h2.isLt; have _ := hy.isLt
    have _ := boolToNat_lt (bxor p2 p1); have _ := boolToNat_lt (bxor py px)
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), boolToNat_inj _ _ (by omega)⟩
  let findPt : G38 → Pt38 → Pt38 := fun g z =>
    match b.find? (fun p => decide (act38 g p = z)) with
    | some p => p
    | none => z
  have hfind : ∀ (g : G38) (z : Pt38), z ∈ shiftBlockMain38 b g →
      findPt g z ∈ b ∧ act38 g (findPt g z) = z := by
    intro g z hz
    rcases (hmem g z).mp hz with ⟨p0, hp0, heq0⟩
    have hsome : ∀ (l : List Pt38) (f : Pt38 → Bool),
        (∃ w ∈ l, f w = true) → ∃ r, l.find? f = some r ∧ r ∈ l ∧ f r = true := by
      intro l f
      induction l with
      | nil => rintro ⟨w, hw, _⟩; cases hw
      | cons a tl ih =>
        rintro ⟨w, hw, hfw⟩
        unfold List.find?
        cases hfa : f a with
        | true => exact ⟨a, rfl, List.Mem.head tl, hfa⟩
        | false =>
          cases hw with
          | head _ => rw [hfa] at hfw; cases hfw
          | tail _ hwt =>
            rcases ih ⟨w, hwt, hfw⟩ with ⟨r, hr, hrm, hfr⟩
            exact ⟨r, hr, List.Mem.tail a hrm, hfr⟩
    rcases hsome b (fun p => decide (act38 g p = z)) ⟨p0, hp0, by simp [heq0]⟩ with ⟨r, hrf, hrm, hfr⟩
    dsimp only [findPt]
    rw [hrf]
    exact ⟨hrm, of_decide_eq_true hfr⟩
  let φ : G38 → Pt38 × Pt38 := fun g => (findPt g (Pt38.ord tx px vx), findPt g (Pt38.ext hy py ty))
  let ψ : Pt38 × Pt38 → G38 := fun pq =>
    match pq.1 with
    | Pt38.ord tp pp vp => (subMod 11 tx tp, bxor px pp, vx.xor vp)
    | Pt38.ext _ _ _ => (⟨0, by omega⟩, false, ⟨false, false, false, false⟩)
  unfold blockMixKeys
  rw [countNat_filterMap_eq]
  apply filter_length_bijection allG38 (orderedPairs b)
    (fun g => decide (Pt38.ord tx px vx ∈ shiftBlockMain38 b g) &&
              decide (Pt38.ext hy py ty ∈ shiftBlockMain38 b g))
    (fun pq => mixPairKeyOpt pq == some (mixKey tx px hy py ty))
    nodup_allG38 (nodup_orderedPairs hnd) φ ψ
  · intro g _ hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    have ⟨hpx_m, hpx_a⟩ := hfind g (Pt38.ord tx px vx) hg.1
    have ⟨hpy_m, hpy_a⟩ := hfind g (Pt38.ext hy py ty) hg.2
    refine ⟨mem_orderedPairs.mpr ⟨hpx_m, hpy_m⟩, ?_⟩
    cases hp1 : findPt g (Pt38.ord tx px vx) with
    | ext _ _ _ => rw [hp1] at hpx_a; cases hpx_a
    | ord t1 p1 v1 =>
      cases hp2 : findPt g (Pt38.ext hy py ty) with
      | ord _ _ _ => rw [hp2] at hpy_a; cases hpy_a
      | ext h2 p2 t2 =>
        rw [hp1] at hpx_a; rw [hp2] at hpy_a
        dsimp [act38] at hpx_a hpy_a
        injection hpx_a with ht1 hp1' hv1
        injection hpy_a with hh2 hp2' ht2
        have hkeq : mixKey t1 p1 h2 p2 t2 = mixKey tx px hy py ty := by
          unfold mixKey
          rw [← ht1, ← ht2, subMod_addMod_eq, ← hh2, ← hp1', ← hp2', bxor_shift]
        change (mixPairKeyOpt (findPt g (Pt38.ord tx px vx), findPt g (Pt38.ext hy py ty)) == some _) = true
        rw [hp1, hp2]
        simp [mixPairKeyOpt, hkeq]
  · rintro ⟨p1', p2'⟩ hpq hq
    rcases mem_orderedPairs.mp hpq with ⟨hp_m, hq_m⟩
    cases p1' with
    | ext _ _ _ => simp [mixPairKeyOpt] at hq
    | ord t1 p1 v1 =>
      cases p2' with
      | ord _ _ _ => simp [mixPairKeyOpt] at hq
      | ext h2e p2 t2 =>
        simp only [mixPairKeyOpt, beq_iff_eq, Option.some.injEq] at hq
        have ⟨hdt, hhh, hdp⟩ := hdec_mix t1 p1 h2e p2 t2 hq
        refine ⟨mem_allG38 _, ?_⟩
        have hact1 : act38 (ψ (Pt38.ord t1 p1 v1, Pt38.ext h2e p2 t2)) (Pt38.ord t1 p1 v1) = Pt38.ord tx px vx := by
          dsimp [ψ, act38]
          rw [addMod_subMod_eq, bxor_inv, Vec4.xor_inv]
        have hact2 : act38 (ψ (Pt38.ord t1 p1 v1, Pt38.ext h2e p2 t2)) (Pt38.ext h2e p2 t2) = Pt38.ext hy py ty := by
          dsimp [ψ, act38]
          rw [hhh, bxor_eq_of_diff p1 p2 (bxor px p1) px py (bxor_inv p1 px) hdp,
              addMod_eq_of_subMod_eq 11 t1 t2 (subMod 11 tx t1) tx ty (addMod_subMod_eq 11 t1 tx) hdt]
        have hx_in : Pt38.ord tx px vx ∈ shiftBlockMain38 b (ψ (Pt38.ord t1 p1 v1, Pt38.ext h2e p2 t2)) :=
          (hmem _ _).mpr ⟨Pt38.ord t1 p1 v1, hp_m, hact1⟩
        have hy_in : Pt38.ext hy py ty ∈ shiftBlockMain38 b (ψ (Pt38.ord t1 p1 v1, Pt38.ext h2e p2 t2)) :=
          (hmem _ _).mpr ⟨Pt38.ext h2e p2 t2, hq_m, hact2⟩
        simp [hx_in, hy_in]
  · intro g _ hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    have ⟨_, hpx_a⟩ := hfind g (Pt38.ord tx px vx) hg.1
    dsimp [φ, ψ]
    cases hp1 : findPt g (Pt38.ord tx px vx) with
    | ext _ _ _ => rw [hp1] at hpx_a; cases hpx_a
    | ord t1 p1 v1 =>
      rw [hp1] at hpx_a; dsimp [act38] at hpx_a
      injection hpx_a with ht1 hp1' hv1
      rcases g with ⟨a, b0, c⟩
      exact Prod.ext (subMod_eq_of_addMod_eq 11 t1 a tx ht1).symm
        (Prod.ext (bxor_solve p1 b0 px hp1').symm (Vec4.xor_solve v1 c vx hv1).symm)
  · rintro ⟨p1', p2'⟩ hpq hq
    rcases mem_orderedPairs.mp hpq with ⟨hp_m, hq_m⟩
    cases p1' with
    | ext _ _ _ => simp [mixPairKeyOpt] at hq
    | ord t1 p1 v1 =>
      cases p2' with
      | ord _ _ _ => simp [mixPairKeyOpt] at hq
      | ext h2e p2 t2 =>
        simp only [mixPairKeyOpt, beq_iff_eq, Option.some.injEq] at hq
        have ⟨hdt, hhh, hdp⟩ := hdec_mix t1 p1 h2e p2 t2 hq
        let g0 := ψ (Pt38.ord t1 p1 v1, Pt38.ext h2e p2 t2)
        have hact1 : act38 g0 (Pt38.ord t1 p1 v1) = Pt38.ord tx px vx := by
          dsimp [g0, ψ, act38]
          rw [addMod_subMod_eq, bxor_inv, Vec4.xor_inv]
        have hact2 : act38 g0 (Pt38.ext h2e p2 t2) = Pt38.ext hy py ty := by
          dsimp [g0, ψ, act38]
          rw [hhh, bxor_eq_of_diff p1 p2 (bxor px p1) px py (bxor_inv p1 px) hdp,
              addMod_eq_of_subMod_eq 11 t1 t2 (subMod 11 tx t1) tx ty (addMod_subMod_eq 11 t1 tx) hdt]
        have ⟨_, hf1⟩ := hfind g0 (Pt38.ord tx px vx) ((hmem _ _).mpr ⟨Pt38.ord t1 p1 v1, hp_m, hact1⟩)
        have ⟨_, hf2⟩ := hfind g0 (Pt38.ext hy py ty) ((hmem _ _).mpr ⟨Pt38.ext h2e p2 t2, hq_m, hact2⟩)
        exact Prod.ext (act38_inj g0 _ _ (hf1.trans hact1.symm))
                       (act38_inj g0 _ _ (hf2.trans hact2.symm))

theorem genBlocksMain38_mix_count (starters : List (List Pt38))
    (hnd : ∀ b ∈ starters, Nodup b)
    (tx : Fin 11) (px : Bool) (vx : Vec4)
    (hy : Fin 3) (py : Bool) (ty : Fin 11) :
    ((genBlocksMain38 starters).filter (fun blk =>
        decide (Pt38.ord tx px vx ∈ blk) && decide (Pt38.ext hy py ty ∈ blk))).length =
      countNat (allMixKeys38 starters) (mixKey tx px hy py ty) := by
  induction starters with
  | nil => rfl
  | cons b bs ih =>
    have h1 : genBlocksMain38 (b :: bs) = allG38.map (shiftBlockMain38 b) ++ genBlocksMain38 bs := rfl
    have h2 : allMixKeys38 (b :: bs) = blockMixKeys b ++ allMixKeys38 bs := rfl
    rw [h1, h2, List.filter_append, List.length_append, countNat_append, filter_length_map]
    rw [shiftBlockMain38_mix_count b (hnd b (List.Mem.head bs)) tx px vx hy py ty]
    rw [ih (fun s hs => hnd s (List.Mem.tail b hs))]

-- 6d. Six-row fill (18 starters on Fin 6 × Fin 11 -> 198 blocks)
def rotFillPt (rt : Fin 6 × Fin 11) : Fin 6 × Fin 11 :=
  let r' : Fin 6 := if rt.1.val < 5 then ⟨(rt.1.val + 1) % 5, by omega⟩ else ⟨5, by omega⟩
  (r', ⟨(4 * rt.2.val) % 11, Nat.mod_lt _ (by omega)⟩)

def rotFillPow (k : Nat) (row : List (Fin 6 × Fin 11)) : List (Fin 6 × Fin 11) :=
  match k with
  | 0 => row
  | k' + 1 => rotFillPow k' (row.map rotFillPt)

def fillStarters38 : List (List (Fin 6 × Fin 11)) :=
  let fixed3 : List (List (Fin 6 × Fin 11)) :=
    [2, 4, 10].map (fun m =>
      [0, 1, 2, 3, 4].map (fun i =>
        (⟨i % 6, Nat.mod_lt _ (by omega)⟩, ⟨(m * 4 ^ i) % 11, Nat.mod_lt _ (by omega)⟩)))
  let base3 : List (List (Fin 6 × Fin 11)) :=
    fillBase38.map (fun row => row.map (fun (r, t) =>
      (⟨r % 6, Nat.mod_lt _ (by omega)⟩, ⟨t % 11, Nat.mod_lt _ (by omega)⟩)))
  fixed3 ++ bindL base3 (fun r => [0, 1, 2, 3, 4].map (fun k => rotFillPow k r))

def liftFillPt (rt : Fin 6 × Fin 11) : Pt38 :=
  Pt38.ext ⟨rt.1.val / 2, by have := rt.1.isLt; omega⟩
           (rt.1.val % 2 == 1)
           rt.2

theorem liftFillPt_inj (a b : Fin 6 × Fin 11) (h : liftFillPt a = liftFillPt b) : a = b := by
  dsimp only [liftFillPt] at h
  injection h with hh hp ht
  have hh' : a.1.val / 2 = b.1.val / 2 := congrArg Fin.val hh
  have hp' : a.1.val % 2 = b.1.val % 2 := by
    have _ : a.1.val % 2 < 2 := Nat.mod_lt _ (by omega)
    have _ : b.1.val % 2 < 2 := Nat.mod_lt _ (by omega)
    cases h1 : a.1.val % 2 <;> cases h2 : b.1.val % 2 <;>
    simp [h1, h2] at hp <;> omega
  exact Prod.ext (Fin.ext (by omega)) ht

-- Pure-kernel finite verification of all 38^11 starter certificates (NO native_decide!)
theorem mainStarters38_len : mainStarters38.length = 22 := rfl

theorem mainStarters38_valid :
    mainStarters38.all (fun b =>
      decide (b.length = 5) && isNodup b && decide ((b.filter isExt38).length ≤ 1)) = true := rfl

theorem sorted_ordKeys38_eq :
    msortFuel 10 (allOrdKeys38 mainStarters38) = ascRangeAux 32 320 := by
  have h : (msortFuel 10 (allOrdKeys38 mainStarters38) == ascRangeAux 32 320) = true := by decide
  simpa using h

theorem sorted_mixKeys38_eq :
    msortFuel 8 (allMixKeys38 mainStarters38) = ascRangeAux 6 60 := by
  have h : (msortFuel 8 (allMixKeys38 mainStarters38) == ascRangeAux 6 60) = true := by decide
  simpa using h

theorem fillStarters38_len : fillStarters38.length = 18 := rfl

theorem fillStarters38_valid :
    fillStarters38.all (fun b => decide (b.length = 5) && isNodup b) = true := rfl

def targetFillKeys38 : List Nat :=
  (ascRangeAux 0 396).filter (fun k => decide (k % 11 ≠ 0))

theorem targetFillKeys38_nodup : Nodup targetFillKeys38 :=
  nodup_filter _ _ (nodup_ascRangeAux 0 396)

theorem sorted_fillKeys38_eq :
    msortFuel 10 (allDiffKeysCyc fillStarters38) = targetFillKeys38 := by
  have h : (msortFuel 10 (allDiffKeysCyc fillStarters38) == targetFillKeys38) = true := by decide
  simpa using h

def blocks38Pt : List (List Pt38) :=
  genBlocksMain38 mainStarters38 ++
  (genBlocksCyc fillStarters38).map (fun b => b.map liftFillPt)

def blocks38 : List (List (Fin 418)) :=
  blocks38Pt.map (fun b => b.map encode38)

theorem subMod11_zero_iff (a b : Fin 11) : (subMod 11 b a).val = 0 ↔ a = b := by
  have ha := a.isLt; have hb := b.isLt
  constructor
  · intro h0
    dsimp only [subMod] at h0
    exact Fin.ext (by omega)
  · intro heq; subst heq
    dsimp only [subMod]; omega

theorem blocks38_is_5gdd : Is5GDD 38 blocks38 := by
  have hm_prop : ∀ b ∈ mainStarters38,
      b.length = 5 ∧ Nodup b ∧ (b.filter isExt38).length ≤ 1 := by
    intro b hb
    have hall := List.all_eq_true.mp mainStarters38_valid b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨hall.1.1, nodup_of_isNodup b hall.1.2, hall.2⟩
  have hf_prop : ∀ b ∈ fillStarters38, b.length = 5 ∧ Nodup b := by
    intro b hb
    have hall := List.all_eq_true.mp fillStarters38_valid b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨hall.1, nodup_of_isNodup b hall.2⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold blocks38 blocks38Pt genBlocksMain38 genBlocksCyc
    rw [List.length_map, List.length_append, List.length_map, length_bindL, length_bindL]
    have h1 : ∀ b ∈ mainStarters38, (allG38.map (shiftBlockMain38 b)).length = 352 := by
      intro b _; rw [List.length_map, length_allG38]
    have h2 : ∀ b ∈ fillStarters38, ((finRange 11).map (shiftBlockCyc b)).length = 11 := by
      intro b _; rw [List.length_map, length_finRange]
    rw [foldr_add_eq_sum _ _ (fun _ => 352) h1, foldr_add_const, mainStarters38_len]
    rw [foldr_add_eq_sum _ _ (fun _ => 11) h2, foldr_add_const, fillStarters38_len]
  · intro blk hblk
    rcases List.mem_map.mp hblk with ⟨b', hb', rfl⟩
    rcases List.mem_append.mp hb' with hmain | hfill
    · rcases mem_bindL.mp hmain with ⟨s, hs, hg⟩
      rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
      have ⟨hlen, hnd, _⟩ := hm_prop s hs
      refine ⟨by simp [shiftBlockMain38, hlen], ?_⟩
      exact nodup_map_of_inj encode38_inj (nodup_map_of_inj (act38_inj g) hnd)
    · rcases List.mem_map.mp hfill with ⟨fb, hfb, rfl⟩
      rcases mem_bindL.mp hfb with ⟨s, hs, ht⟩
      rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
      have ⟨hlen, hnd⟩ := hf_prop s hs
      refine ⟨by simp [shiftBlockCyc, hlen], ?_⟩
      apply nodup_map_of_inj encode38_inj
      apply nodup_map_of_inj liftFillPt_inj
      apply nodup_map_of_inj _ hnd
      intro p q h
      exact Prod.ext (Prod.mk.inj h).1 (addMod_cancel_left 11 p.2 q.2 t (Prod.mk.inj h).2)
  · intro x y hxy
    let px := decode38Fin x
    let py := decode38Fin y
    have hpx : encode38 px = x := encode38_decode38Fin x
    have hpy : encode38 py = y := encode38_decode38Fin y
    have hpxy : px ≠ py := fun h => hxy (by rw [← hpx, ← hpy, h])
    have hteam_iff : x.val % 11 = y.val % 11 ↔ team38 px = team38 py := by
      rw [← hpx, ← hpy, encode38_mod11, encode38_mod11]
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    unfold blocks38 blocks38Pt
    rw [filter_length_map]
    have hpred : (fun b : List Pt38 =>
        decide (x ∈ b.map encode38) && decide (y ∈ b.map encode38)) =
        (fun b => decide (px ∈ b) && decide (py ∈ b)) := by
      funext b
      rw [← hpx, ← hpy]
      simp only [mem_map_iff_of_inj encode38_inj]
    rw [hpred, List.filter_append, List.length_append]
    have filter_zero : ∀ {α : Type} (l : List α) (p : α → Bool),
        (∀ a ∈ l, p a = false) → (l.filter p).length = 0 := by
      intro α l p h
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter, h a (List.Mem.head t)]
        exact ih (fun z hz => h z (List.Mem.tail a hz))
    have fill_no_ord : ∀ (to : Fin 11) (po : Bool) (vo : Vec4) (q : Pt38),
        (((genBlocksCyc fillStarters38).map (fun b => b.map liftFillPt)).filter
          (fun b => decide (Pt38.ord to po vo ∈ b) && decide (q ∈ b))).length = 0 := by
      intro to po vo q
      apply filter_zero
      intro b hb
      rcases List.mem_map.mp hb with ⟨fb, _, rfl⟩
      have hnot : Pt38.ord to po vo ∉ fb.map liftFillPt := by
        intro hm
        rcases List.mem_map.mp hm with ⟨rt, _, heq⟩
        cases heq
      simp [hnot]
    have fill_no_ord_r : ∀ (q : Pt38) (to : Fin 11) (po : Bool) (vo : Vec4),
        (((genBlocksCyc fillStarters38).map (fun b => b.map liftFillPt)).filter
          (fun b => decide (q ∈ b) && decide (Pt38.ord to po vo ∈ b))).length = 0 := by
      intro q to po vo
      apply filter_zero
      intro b hb
      rcases List.mem_map.mp hb with ⟨fb, _, rfl⟩
      have hnot : Pt38.ord to po vo ∉ fb.map liftFillPt := by
        intro hm
        rcases List.mem_map.mp hm with ⟨rt, _, heq⟩
        cases heq
      simp [hnot]
    cases hpx_eq : px with
    | ord tx p1 vx =>
      cases hpy_eq : py with
      | ord ty p2 vy =>
        rw [fill_no_ord, Nat.add_zero]
        have hne : Pt38.ord tx p1 vx ≠ Pt38.ord ty p2 vy := by
          rw [← hpx_eq, ← hpy_eq]; exact hpxy
        rw [genBlocksMain38_ord_count mainStarters38 (fun s hs => (hm_prop s hs).2.1)
              tx ty p1 p2 vx vy hne]
        rw [← countNat_msortFuel 10 (allOrdKeys38 mainStarters38) (ordKey tx p1 vx ty p2 vy)]
        rw [sorted_ordKeys38_eq, countNat_of_nodup (nodup_ascRangeAux 32 320)]
        have hlt : ordKey tx p1 vx ty p2 vy < 352 := by
          unfold ordKey
          have := (subMod 11 ty tx).isLt; have := boolToNat_lt (bxor p2 p1); have := (vy.xor vx).toNat_lt
          omega
        have hge32 : 32 ≤ ordKey tx p1 vx ty p2 vy ↔ tx ≠ ty := by
          unfold ordKey
          have h1 := (subMod 11 ty tx).isLt; have h2 := boolToNat_lt (bxor p2 p1); have h3 := (vy.xor vx).toNat_lt
          constructor
          · intro hge heq; have h0 := (subMod11_zero_iff tx ty).mpr heq; omega
          · intro hne'; have hne0 : (subMod 11 ty tx).val ≠ 0 := fun h0 => hne' ((subMod11_zero_iff tx ty).mp h0); omega
        have htxty : x.val % 11 = y.val % 11 ↔ tx = ty := by
          rw [hteam_iff, hpx_eq, hpy_eq]; rfl
        by_cases ht : x.val % 11 = y.val % 11
        · have heq : tx = ty := htxty.mp ht
          have hnot : ordKey tx p1 vx ty p2 vy ∉ ascRangeAux 32 320 := by
            rw [mem_ascRangeAux]; exact fun h => (hge32.mp h.1) heq
          simp [ht, hnot]
        · have hne' : tx ≠ ty := fun h => ht (htxty.mpr h)
          have hok : ordKey tx p1 vx ty p2 vy ∈ ascRangeAux 32 320 := by
            rw [mem_ascRangeAux]; exact ⟨hge32.mpr hne', by omega⟩
          simp [ht, hok]
      | ext hy p2 ty =>
        rw [fill_no_ord, Nat.add_zero]
        rw [genBlocksMain38_mix_count mainStarters38 (fun s hs => (hm_prop s hs).2.1)
              tx p1 vx hy p2 ty]
        rw [← countNat_msortFuel 8 (allMixKeys38 mainStarters38) (mixKey tx p1 hy p2 ty)]
        rw [sorted_mixKeys38_eq, countNat_of_nodup (nodup_ascRangeAux 6 60)]
        have hlt : mixKey tx p1 hy p2 ty < 66 := by
          unfold mixKey
          have := (subMod 11 ty tx).isLt; have := hy.isLt; have := boolToNat_lt (bxor p2 p1); omega
        have hge6 : 6 ≤ mixKey tx p1 hy p2 ty ↔ tx ≠ ty := by
          unfold mixKey
          have h1 := (subMod 11 ty tx).isLt; have h2 := hy.isLt; have h3 := boolToNat_lt (bxor p2 p1)
          constructor
          · intro hge heq; have h0 := (subMod11_zero_iff tx ty).mpr heq; omega
          · intro hne'; have hne0 : (subMod 11 ty tx).val ≠ 0 := fun h0 => hne' ((subMod11_zero_iff tx ty).mp h0); omega
        have htxty : x.val % 11 = y.val % 11 ↔ tx = ty := by
          rw [hteam_iff, hpx_eq, hpy_eq]; rfl
        by_cases ht : x.val % 11 = y.val % 11
        · have heq : tx = ty := htxty.mp ht
          have hnot : mixKey tx p1 hy p2 ty ∉ ascRangeAux 6 60 := by
            rw [mem_ascRangeAux]; exact fun h => (hge6.mp h.1) heq
          simp [ht, hnot]
        · have hne' : tx ≠ ty := fun h => ht (htxty.mpr h)
          have hok : mixKey tx p1 hy p2 ty ∈ ascRangeAux 6 60 := by
            rw [mem_ascRangeAux]; exact ⟨hge6.mpr hne', by omega⟩
          simp [ht, hok]
    | ext hx p1 tx =>
      cases hpy_eq : py with
      | ord ty p2 vy =>
        rw [fill_no_ord_r, Nat.add_zero]
        have hcomm : (fun b : List Pt38 =>
            decide (Pt38.ext hx p1 tx ∈ b) && decide (Pt38.ord ty p2 vy ∈ b)) =
            (fun b : List Pt38 =>
            decide (Pt38.ord ty p2 vy ∈ b) && decide (Pt38.ext hx p1 tx ∈ b)) := by
          funext b; exact Bool.and_comm _ _
        rw [hcomm]
        rw [genBlocksMain38_mix_count mainStarters38 (fun s hs => (hm_prop s hs).2.1)
              ty p2 vy hx p1 tx]
        rw [← countNat_msortFuel 8 (allMixKeys38 mainStarters38) (mixKey ty p2 hx p1 tx)]
        rw [sorted_mixKeys38_eq, countNat_of_nodup (nodup_ascRangeAux 6 60)]
        have hlt : mixKey ty p2 hx p1 tx < 66 := by
          unfold mixKey
          have := (subMod 11 tx ty).isLt; have := hx.isLt; have := boolToNat_lt (bxor p1 p2); omega
        have hge6 : 6 ≤ mixKey ty p2 hx p1 tx ↔ ty ≠ tx := by
          unfold mixKey
          have h1 := (subMod 11 tx ty).isLt; have h2 := hx.isLt; have h3 := boolToNat_lt (bxor p1 p2)
          constructor
          · intro hge heq; have h0 := (subMod11_zero_iff ty tx).mpr heq; omega
          · intro hne'; have hne0 : (subMod 11 tx ty).val ≠ 0 := fun h0 => hne' ((subMod11_zero_iff ty tx).mp h0); omega
        have htxty : x.val % 11 = y.val % 11 ↔ ty = tx := by
          rw [hteam_iff, hpx_eq, hpy_eq]; exact ⟨Eq.symm, Eq.symm⟩
        by_cases ht : x.val % 11 = y.val % 11
        · have heq : ty = tx := htxty.mp ht
          have hnot : mixKey ty p2 hx p1 tx ∉ ascRangeAux 6 60 := by
            rw [mem_ascRangeAux]; exact fun h => (hge6.mp h.1) heq
          simp [ht, hnot]
        · have hne' : ty ≠ tx := fun h => ht (htxty.mpr h)
          have hok : mixKey ty p2 hx p1 tx ∈ ascRangeAux 6 60 := by
            rw [mem_ascRangeAux]; exact ⟨hge6.mpr hne', by omega⟩
          simp [ht, hok]
      | ext hy p2 ty =>
        have hne : Pt38.ext hx p1 tx ≠ Pt38.ext hy p2 ty := by
          rw [← hpx_eq, ← hpy_eq]; exact hpxy
        have hmain_zero : ((genBlocksMain38 mainStarters38).filter (fun b =>
            decide (Pt38.ext hx p1 tx ∈ b) && decide (Pt38.ext hy p2 ty ∈ b))).length = 0 := by
          apply filter_zero
          intro b hb
          rcases mem_bindL.mp hb with ⟨s, hs, hg⟩
          rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
          have hle1 : (s.filter isExt38).length ≤ 1 := (hm_prop s hs).2.2
          have hle1' : ((shiftBlockMain38 s g).filter isExt38).length ≤ 1 := by
            unfold shiftBlockMain38
            rw [filter_length_map]
            have hfeq : (fun a => isExt38 (act38 g a)) = isExt38 := by
              funext a; exact act38_isExt g a
            rw [hfeq]
            exact hle1
          cases hpred_val : (decide (Pt38.ext hx p1 tx ∈ shiftBlockMain38 s g) &&
                             decide (Pt38.ext hy p2 ty ∈ shiftBlockMain38 s g)) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred_val
            exact False.elim (no_two_ext_of_count_le1 (shiftBlockMain38 s g) hle1'
              (Pt38.ext hx p1 tx) (Pt38.ext hy p2 ty) hne rfl rfl hpred_val.1 hpred_val.2)
        rw [hmain_zero, Nat.zero_add, filter_length_map]
        let rx : Fin 6 × Fin 11 := (⟨2 * hx.val + boolToNat p1, by have := hx.isLt; have := boolToNat_lt p1; omega⟩, tx)
        let ry : Fin 6 × Fin 11 := (⟨2 * hy.val + boolToNat p2, by have := hy.isLt; have := boolToNat_lt p2; omega⟩, ty)
        have hlx : liftFillPt rx = Pt38.ext hx p1 tx := by
          dsimp only [liftFillPt, rx]
          have hh := hx.isLt; have hp := boolToNat_lt p1
          have h1 : (⟨(2 * hx.val + boolToNat p1) / 2, by omega⟩ : Fin 3) = hx :=
            Fin.ext (by dsimp only; omega)
          have h2 : ((2 * hx.val + boolToNat p1) % 2 == 1) = p1 := by
            cases p1
            · simp only [boolToNat, ite_false]
              have hm : (2 * hx.val + 0) % 2 = 0 := by omega
              rw [hm]; rfl
            · simp only [boolToNat, ite_true]
              have hm : (2 * hx.val + 1) % 2 = 1 := by omega
              rw [hm]; rfl
          rw [h1, h2]
        have hly : liftFillPt ry = Pt38.ext hy p2 ty := by
          dsimp only [liftFillPt, ry]
          have hh := hy.isLt; have hp := boolToNat_lt p2
          have h1 : (⟨(2 * hy.val + boolToNat p2) / 2, by omega⟩ : Fin 3) = hy :=
            Fin.ext (by dsimp only; omega)
          have h2 : ((2 * hy.val + boolToNat p2) % 2 == 1) = p2 := by
            cases p2
            · simp only [boolToNat, ite_false]
              have hm : (2 * hy.val + 0) % 2 = 0 := by omega
              rw [hm]; rfl
            · simp only [boolToNat, ite_true]
              have hm : (2 * hy.val + 1) % 2 = 1 := by omega
              rw [hm]; rfl
          rw [h1, h2]
        have hrne : rx ≠ ry := fun h => hne (by rw [← hlx, ← hly, h])
        have hpred_fill : (fun b : List (Fin 6 × Fin 11) =>
            decide (Pt38.ext hx p1 tx ∈ b.map liftFillPt) &&
            decide (Pt38.ext hy p2 ty ∈ b.map liftFillPt)) =
            (fun b => decide (rx ∈ b) && decide (ry ∈ b)) := by
          funext b
          rw [← hlx, ← hly]
          simp only [mem_map_iff_of_inj liftFillPt_inj]
        rw [hpred_fill,
            genBlocksCyc_pair_count fillStarters38 (fun s hs => (hf_prop s hs).2) rx ry hrne]
        rw [← countNat_msortFuel 10 (allDiffKeysCyc fillStarters38) (diffKeyCyc rx ry)]
        rw [sorted_fillKeys38_eq, countNat_of_nodup targetFillKeys38_nodup]
        have hk_lt : diffKeyCyc rx ry < 396 := by
          unfold diffKeyCyc
          have := rx.1.isLt; have := ry.1.isLt; have := (subMod 11 ty tx).isLt; omega
        have hk_mod : diffKeyCyc rx ry % 11 = (subMod 11 ty tx).val := by
          unfold diffKeyCyc
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (subMod 11 ty tx).isLt]
        have htxty : x.val % 11 = y.val % 11 ↔ tx = ty := by
          rw [hteam_iff, hpx_eq, hpy_eq]; rfl
        have hmem_tgt : diffKeyCyc rx ry ∈ targetFillKeys38 ↔ x.val % 11 ≠ y.val % 11 := by
          unfold targetFillKeys38
          rw [List.mem_filter, mem_ascRangeAux, decide_eq_true_eq, hk_mod]
          constructor
          · rintro ⟨_, hne0⟩ heq
            exact hne0 ((subMod11_zero_iff tx ty).mpr (htxty.mp heq))
          · intro hneq
            exact ⟨⟨Nat.zero_le _, hk_lt⟩, fun h0 => hneq (htxty.mpr ((subMod11_zero_iff tx ty).mp h0))⟩
        by_cases ht : x.val % 11 = y.val % 11
        · have hnm : diffKeyCyc rx ry ∉ targetFillKeys38 := fun hm => (hmem_tgt.mp hm) ht
          simp [ht, hnm]
        · have hm : diffKeyCyc rx ry ∈ targetFillKeys38 := hmem_tgt.mpr ht
          simp [ht, hm]

theorem exists_5gdd_38 : ∃ B : List (List (Fin (11 * 38))), Is5GDD 38 B :=
  ⟨blocks38, blocks38_is_5gdd⟩

#print axioms exists_5gdd_26
#print axioms exists_5gdd_38

end GeminiVerify26_38
