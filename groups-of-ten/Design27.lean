-- Adapted from the two-layer proof in GeminiVerify (eleven groups).
namespace Design27

-- ============================================================================
-- 1. Core Definition of an Index-1 5-GDD of type g^27
-- ============================================================================

def Nodup {α : Type} : List α → Prop
  | [] => True
  | a :: t => a ∉ t ∧ Nodup t

def Is5GDD (g : Nat) (B : List (List (Fin (27 * g)))) : Prop :=
  B.length = 27 * 26 * g * g / 20 ∧
  (∀ b ∈ B, b.length = 5 ∧ Nodup b) ∧
  (∀ x y : Fin (27 * g), x ≠ y →
    (B.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      if x.val % 27 = y.val % 27 then 0 else 1)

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
-- 4. Two-Layer Cyclic 5-GDD Theorem (27 groups)
--    Using O(N log N) Pure-Kernel Merge Sort!
-- ============================================================================

def twoLayerEnc (g n : Nat) (h : 2 * n = 27 * g) (p : Bool × Fin n) : Fin (27 * g) :=
  ⟨(if p.1 then n else 0) + p.2.val, by
    rcases p with ⟨l, i⟩
    have hi := i.isLt
    cases l <;> simp <;> omega⟩

def twoLayerDec (g n : Nat) (h : 2 * n = 27 * g) (x : Fin (27 * g)) : Bool × Fin n :=
  if hlt : x.val < n then
    (false, ⟨x.val, hlt⟩)
  else
    (true, ⟨x.val - n, by have := x.isLt; omega⟩)

theorem twoLayerEnc_dec (g n : Nat) (h : 2 * n = 27 * g) (x : Fin (27 * g)) :
    twoLayerEnc g n h (twoLayerDec g n h x) = x := by
  unfold twoLayerDec twoLayerEnc
  split
  · apply Fin.ext; simp
  · apply Fin.ext; simp; omega

theorem twoLayerDec_enc (g n : Nat) (h : 2 * n = 27 * g) (p : Bool × Fin n) :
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

theorem twoLayerEnc_inj (g n : Nat) (h : 2 * n = 27 * g) (p q : Bool × Fin n)
    (heq : twoLayerEnc g n h p = twoLayerEnc g n h q) : p = q := by
  have := congrArg (twoLayerDec g n h) heq
  rw [twoLayerDec_enc, twoLayerDec_enc] at this
  exact this

theorem twoLayer_mod27 (g n : Nat) (h : 2 * n = 27 * g) (h27 : n % 27 = 0)
    (p : Bool × Fin n) : (twoLayerEnc g n h p).val % 27 = p.2.val % 27 := by
  rcases p with ⟨l, i⟩
  unfold twoLayerEnc
  cases l with
  | false => simp
  | true => simp [Nat.add_mod, h27]

theorem subMod_mod27_zero_iff (n : Nat) (h27 : n % 27 = 0) (a b : Fin n) :
    (subMod n a b).val % 27 = 0 ↔ a.val % 27 = b.val % 27 := by
  have hb := b.isLt
  have hmod27 : ((a.val + n - b.val) % n) % 27 = (a.val + n - b.val) % 27 := by
    have hdiv : 27 ∣ n := ⟨n / 27, by omega⟩
    exact Nat.mod_mod_of_dvd (a.val + n - b.val) hdiv
  change ((a.val + n - b.val) % n) % 27 = 0 ↔ a.val % 27 = b.val % 27
  rw [hmod27]
  omega

def twoLayerKey (n : Nat) (pq : (Bool × Fin n) × (Bool × Fin n)) : Nat :=
  ((if pq.1.1 then 2 else 0) + (if pq.2.1 then 1 else 0)) * n + (subMod n pq.2.2 pq.1.2).val

def twoLayerTarget (n : Nat) : List Nat :=
  (ascRangeAux 0 (4 * n)).filter (fun k => (k % n) % 27 != 0)

theorem mem_twoLayerTarget (n k : Nat) :
    k ∈ twoLayerTarget n ↔ k < 4 * n ∧ (k % n) % 27 ≠ 0 := by
  unfold twoLayerTarget
  rw [List.mem_filter, mem_ascRangeAux]
  simp only [bne_iff_ne, ne_eq, Nat.zero_le, true_and, Nat.zero_add]

theorem nodup_twoLayerTarget (n : Nat) : Nodup (twoLayerTarget n) :=
  nodup_filter _ _ (nodup_ascRangeAux 0 (4 * n))

theorem twoLayer_theorem (g n : Nat) (hg : g = 10) (h2n : 2 * n = 27 * g) (h27 : n % 27 = 0)
    (S : List (List (Bool × Fin n)))
    (hlenS : S.length = 26)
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
    rw [foldr_add_eq_sum S _ (fun _ => n) hlen_each, foldr_add_const, hlenS, hg]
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
    have hmod_iff : d.val % 27 = 0 ↔ x.val % 27 = y.val % 27 := by
      rw [← hpx_eq, ← hpy_eq, twoLayer_mod27 g n h2n h27 px, twoLayer_mod27 g n h2n h27 py]
      exact (subMod_mod27_zero_iff n h27 py.2 px.2).trans eq_comm
    have hmem_iff : key ∈ twoLayerTarget n ↔ key < 4 * n ∧ d.val % 27 ≠ 0 := by
      rw [mem_twoLayerTarget, hkeymod]
    by_cases h27eq : x.val % 27 = y.val % 27
    · have hd0 : d.val % 27 = 0 := hmod_iff.mpr h27eq
      have hnotmem : key ∉ twoLayerTarget n := fun hm => (hmem_iff.mp hm).2 hd0
      simp [h27eq, hnotmem]
    · have hdne : d.val % 27 ≠ 0 := fun h0 => h27eq (hmod_iff.mp h0)
      have hmem : key ∈ twoLayerTarget n := hmem_iff.mpr ⟨hlt4, hdne⟩
      simp [h27eq, hmem]

-- ============================================================================
-- 5. Instantiate on 270 points
-- ============================================================================

def mkTwoLayer (n : Nat) (hn : 0 < n) (rows : List (List Nat)) : List (List (Bool × Fin n)) :=
  let toP (x : Nat) : Bool × Fin n :=
    (x ≥ n, ⟨x % n, Nat.mod_lt _ hn⟩)
  let swap (x : Nat) : Bool × Fin n :=
    (x < n, ⟨(109*x) % n, Nat.mod_lt _ hn⟩)
  rows.map (fun r => r.map toP) ++ (rows.drop 4).map (fun r => r.map swap)

def raw : List (List Nat) := [[87, 113, 39, 73, 263], [66, 134, 202, 243, 235], [32, 94, 242, 241, 228], [26, 67, 147, 221, 187], [0, 91, 230, 213, 185], [0, 170, 219, 226, 200], [0, 33, 166, 221, 231], [0, 146, 258, 182, 158], [0, 172, 143, 140, 260], [0, 155, 222, 247, 253], [0, 178, 217, 261, 263], [0, 157, 179, 232, 241], [0, 3, 251, 262, 267], [0, 31, 187, 225, 245], [0, 39, 183, 204, 246]]

def starters := mkTwoLayer 135 (by decide) raw

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem valid :
    Is5GDD 10 ((developCyclic 135 starters).map (fun b => b.map (twoLayerEnc 10 135 (by decide)))) :=
  twoLayer_theorem 10 135 rfl (by decide) (by decide) starters (by decide) (by decide) (by decide)

theorem exists_5gdd : ∃ B : List (List (Fin 270)), Is5GDD 10 B := ⟨_, valid⟩
#print axioms exists_5gdd
end Design27
