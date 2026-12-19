import GeminiVerify

/- Additional checks for the other three entries on the eleven-group list.
   Uses GeminiVerify's cyclic development theorem and local fill machinery.
   This file is part of the construction, independent review is separate. -/
namespace GeminiVerify

def asLayers (n : Nat) (hn : 0 < n) (rows : List (List Nat)) :=
  rows.map fun b => b.map fun x => (decide (x ≥ n), (⟨x % n, Nat.mod_lt _ hn⟩ : Fin n))

-- Ling, Chapter 3, Lemma 88.
def ling22 : List (List Nat) :=
  let fixed := [[1,3,9,27,81],[137,169,144,190,207]]
  let seeds := [[0,1,5,21,123],[0,10,125,126,174],
                [0,19,196,208,226],[0,17,151,170,212]]
  fixed ++ bindL seeds fun b => [1,3,9,27,81].map fun k =>
    b.map fun x => (x/121)*121 + (x*k)%121

set_option maxRecDepth 3000 in
theorem exists_5gdd_22 : ∃ B : List (List (Fin 242)), Is5GDD 22 B :=
  ⟨_, twoLayer_theorem 22 121 (by decide) (by decide) (asLayers 121 (by decide) ling22)
    (by decide) (by decide) (by decide)⟩

def rows26 : List (List Nat) :=
  [[78, 57, 91, 81, 143], [0, 45, 214, 246, 212], [0, 111, 284, 162, 260], [0, 2, 257, 234, 221], [0, 250, 186, 243, 180], [0, 216, 188, 278, 283], [0, 223, 241, 152, 203], [0, 163, 237, 190, 153], [0, 107, 160, 168, 177], [0, 39, 236, 265, 277], [0, 9, 181, 200, 249], [0, 211, 215, 261, 276], [0, 52, 144, 244, 245], [0, 217, 233, 247, 273], [0, 57, 202, 227, 285]]

-- 12 = +1 mod 11 and -1 mod 13.
def reflected26 := rows26 ++ (rows26.drop 4).map fun b =>
  b.map fun x => (1-x/143)*143+(12*x)%143

set_option maxRecDepth 3000 in
theorem exists_5gdd_26 : ∃ B : List (List (Fin 286)), Is5GDD 26 B :=
  ⟨_, twoLayer_theorem 26 143 (by decide) (by decide) (asLayers 143 (by decide) reflected26)
    (by decide) (by decide) (by decide)⟩

#print axioms exists_5gdd_22
#print axioms exists_5gdd_26

-- Rotation on the even-weight binary words of length five.
def rotate38 (v k : Nat) : Nat :=
  let w := v + 16 * ((v + v/2 + v/4 + v/8) % 2)
  (w * 2^k + w / 2^(5-k)) % 16

def seeds38 : List (List Nat × Nat) :=
  [([46,141,171,295,111],0), ([35,134,172,296,97],0),
   ([0,310,60,144,123],1), ([32,329,148,244],2),
   ([32,330,147,242],3), ([32,231,153,344],4)]

def point38 (i t : Nat) : Fin 38 × Fin 11 :=
  (⟨i%38, Nat.mod_lt _ (by decide)⟩, ⟨t%11, Nat.mod_lt _ (by decide)⟩)

abbrev P := Fin 38 × Fin 11
abbrev U := Fin 32
abbrev T := U × Fin 11

-- The flag is true only for the local fill on the last six rows.
def seeds : List (Bool × List P) :=
  (bindL seeds38 fun s =>
    (if s.2 == 0 then [0] else [0,1,2,3,4]).map fun k =>
      let b := s.1.map fun x =>
        point38 (16 * (x/16%2) + rotate38 (x%16) k) (x/32*4^k)
      (false, if s.2 < 2 then b else point38 (32+2*(s.2-2)) 0 :: b)) ++
  fill6Starters.map fun b => (true, b.map fun p => point38 (32+p.1.val) p.2.val)

def rowShift (u : U) (x : Fin 38) : Fin 38 :=
  ⟨(x.val ^^^ (if x.val < 32 then u.val else u.val/16)) % 38, Nat.mod_lt _ (by decide)⟩

def act (s : T) (x : P) : P := (rowShift s.1 x.1, addMod 11 x.2 s.2)
def back (s : T) (x : P) : P := (rowShift s.1 x.1, subMod 11 x.2 s.2)

def shifts (f : Bool) : List T :=
  bindL (if f then [0] else finRange 32) fun u => (finRange 11).map fun t => (u,t)

def blocks38 := bindL seeds fun s => (shifts s.1).map fun t => s.2.map (act t)

-- Canonical form of an ordered pair of rows under the binary action.
def orbit (i j : Fin 38) : Nat :=
  if i.val < 32 then (rowShift ⟨i.val%32,Nat.mod_lt _ (by decide)⟩ j).val
  else if j.val < 32 then 6 + (rowShift ⟨j.val%32,Nat.mod_lt _ (by decide)⟩ i).val
  else 44 + 6*(i.val-32) + (j.val-32)

def anchor (i j : Fin 38) : U :=
  if i.val < 32 then ⟨i.val%32,Nat.mod_lt _ (by decide)⟩
  else if j.val < 32 then ⟨j.val%32,Nat.mod_lt _ (by decide)⟩
  else 0

def ux (a b : U) : U := ⟨(a.val ^^^ b.val)%32,Nat.mod_lt _ (by decide)⟩
def code (x y : P) := 11*orbit x.1 y.1 + (subMod 11 y.2 x.2).val

theorem row_inv : ∀ (u : U) (i : Fin 38), rowShift u (rowShift u i) = i := by decide
theorem ux_inv : ∀ (a b : U), ux a (ux a b) = b ∧ ux a (ux b a) = b := by decide
theorem orbit_lt : ∀ i j, orbit i j < 80 := by decide

def decode (n : Nat) (a : U) : Nat × Nat :=
  if n < 38 then (a.val,(rowShift a ⟨n%38,Nat.mod_lt _ (by decide)⟩).val)
  else if n < 44 then ((rowShift a ⟨(n-6)%38,Nat.mod_lt _ (by decide)⟩).val,a.val)
  else ((n-44)/6+32,(n-44)%6+32)
theorem decode_ok : ∀ i j, decode (orbit i j) (anchor i j) = (i.val,j.val) := by decide

theorem pair_inj {i j k l : Fin 38} (ho : orbit i j = orbit k l)
    (ha : anchor i j = anchor k l) : i = k ∧ j = l := by
  have h := decode_ok i j
  rw [ho, ha, decode_ok] at h
  exact ⟨Fin.ext (Prod.mk.inj h).1.symm, Fin.ext (Prod.mk.inj h).2.symm⟩

-- Four low bits and the high bit are independent.
def low (u : U) : Fin 16 := ⟨u.val%16,Nat.mod_lt _ (by decide)⟩
def high (u : U) : Fin 2 := ⟨(u.val/16)%2,Nat.mod_lt _ (by decide)⟩
def xorF {n : Nat} (a b : Fin n) : Fin n :=
  ⟨(a.val ^^^ b.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
theorem lows : ∀ a b, low (ux a b) = xorF (low a) (low b) := by decide
theorem highs : ∀ a b, high (ux a b) = xorF (high a) (high b) := by decide
theorem feq : ∀ a b, low a = low b → high a = high b → a = b := by decide
theorem low_cancel : ∀ a b c : Fin 16, xorF (xorF a c) (xorF b c) = xorF a b := by decide
theorem high_cancel : ∀ a b c : Fin 2, xorF (xorF a c) (xorF b c) = xorF a b := by decide
theorem ux_cancel (a b c : U) : ux (ux a c) (ux b c) = ux a b := by
  apply feq
  · simp only [lows,low_cancel]
  · simp only [highs,high_cancel]

def finpart (i : Fin 38) : U := ⟨i.val%32,Nat.mod_lt _ (by decide)⟩
theorem row_type : ∀ u i, (rowShift u i).val < 32 ↔ i.val < 32 := by decide
theorem fp_move : ∀ u i, i.val < 32 → finpart (rowShift u i) = ux (finpart i) u := by decide
theorem hole_move : ∀ u i, ¬ i.val < 32 →
    (rowShift u i).val = 32 + 2*((i.val-32)/2) + (xorF (⟨i.val%2,by omega⟩ : Fin 2) (high u)).val := by decide
theorem hole_index : ∀ u i, ¬ i.val < 32 →
    ((rowShift u i).val-32)/2 = (i.val-32)/2 := by decide
theorem hole_bit : ∀ u i, ¬ i.val < 32 →
    (⟨(rowShift u i).val%2,by omega⟩ : Fin 2) =
      xorF (⟨i.val%2,by omega⟩ : Fin 2) (high u) := by decide

theorem twice (u a : U) (j : Fin 38) :
    rowShift (ux a u) (rowShift u j) = rowShift a j := by
  by_cases h : j.val < 32
  · have h1 := (row_type u j).mpr h
    have h2 := (row_type (ux a u) _).mpr h1
    have h3 := (row_type a j).mpr h
    have he : finpart (rowShift (ux a u) (rowShift u j)) = finpart (rowShift a j) := by
      rw [fp_move _ _ h1, fp_move _ _ h, fp_move _ _ h, ux_cancel]
    apply Fin.ext
    have := congrArg Fin.val he
    simpa only [finpart,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3] using this
  · have h1 := mt (row_type u j).mp h
    apply Fin.ext
    rw [hole_move _ _ h1,hole_move a _ h,hole_index _ _ h,hole_bit _ _ h,highs,high_cancel]

theorem orbit_move : ∀ (u : U) (i j : Fin 38),
    (orbit i j < 44 ∨ u = 0) →
    orbit (rowShift u i) (rowShift u j) = orbit i j ∧
    anchor (rowShift u i) (rowShift u j) = ux (anchor i j) u := by
  intro u i j h
  have hf : ∀ i : Fin 38, (⟨i.val%32,Nat.mod_lt _ (by decide)⟩ : U) = finpart i := fun _ => rfl
  by_cases hi : i.val < 32
  · simp only [orbit,anchor,row_type,hi,if_true,hf,fp_move u i hi,twice,and_self]
  · by_cases hj : j.val < 32
    · simp only [orbit,anchor,row_type,hi,hj,if_false,if_true,hf,fp_move u j hj,twice,and_self]
    · have hz : u = 0 := h.resolve_left (by simp [orbit,hi,hj] <;> omega)
      subst u
      have h0 : ∀ i, rowShift 0 i = i := by decide
      have hu : ∀ a, ux a 0 = a := by decide
      simp [h0,hu]

theorem sub_inv : ∀ a b : Fin 11, addMod 11 (subMod 11 a b) b = a ∧
    subMod 11 a (subMod 11 a b) = b ∧ subMod 11 (addMod 11 a b) b = a := by decide

theorem act_back (s : T) (x : P) : act s (back s x) = x :=
  Prod.ext (row_inv _ _) (sub_inv _ _).1

theorem back_act (s : T) (x : P) : back s (act s x) = x :=
  Prod.ext (row_inv _ _) (sub_inv _ _).2.2

def offset (x y p q : P) : T :=
  (ux (anchor p.1 q.1) (anchor x.1 y.1), subMod 11 x.2 p.2)

theorem move_ok (s : T) (p q : P) (h : orbit p.1 q.1 < 44 ∨ s.1 = 0) :
    code (act s p) (act s q) = code p q ∧ offset (act s p) (act s q) p q = s := by
  have ⟨ho,ha⟩ := orbit_move _ _ _ h
  unfold code offset act
  dsimp only
  rw [ho,ha,subMod_addMod_eq,(ux_inv _ _).1]
  exact ⟨rfl,Prod.ext rfl (subMod_eq_of_addMod_eq 11 p.2 s.2 _ rfl).symm⟩

theorem move_to (x y p q : P) (hc : code p q = code x y) :
    let s := offset x y p q
    (orbit p.1 q.1 ≥ 44 → s.1 = 0) ∧ act s p = x ∧ act s q = y := by
  intro s
  unfold code at hc
  have _ := (subMod 11 q.2 p.2).isLt
  have _ := (subMod 11 y.2 x.2).isLt
  have ho : orbit p.1 q.1 = orbit x.1 y.1 := by omega
  have hd : subMod 11 q.2 p.2 = subMod 11 y.2 x.2 := Fin.ext (by omega)
  have hz : orbit p.1 q.1 ≥ 44 → s.1 = 0 := by
    have hz' : ∀ i j, orbit i j ≥ 44 → anchor i j = 0 := by decide
    intro hh
    show ux (anchor p.1 q.1) (anchor x.1 y.1) = 0
    rw [hz' _ _ hh, hz' _ _ (ho ▸ hh)]
    rfl
  have hw := orbit_move s.1 p.1 q.1 (by by_cases h : orbit p.1 q.1 ≥ 44
                                        · exact .inr (hz h)
                                        · exact .inl (by omega))
  have ha : ux (anchor p.1 q.1) s.1 = anchor x.1 y.1 := (ux_inv _ _).1
  have hp := pair_inj (hw.1.trans ho) (hw.2.trans ha)
  have ht : addMod 11 p.2 s.2 = x.2 := addMod_subMod_eq _ _ _
  refine ⟨hz,Prod.ext hp.1 ht,Prod.ext hp.2 ?_⟩
  have e := subMod_addMod_eq 11 p.2 q.2 s.2
  rw [ht,hd] at e
  have e' := congrArg (addMod 11 x.2) e
  rw [addMod_subMod_eq,addMod_subMod_eq] at e'
  exact e'

theorem mem_shifts (f : Bool) (t : T) : t ∈ shifts f ↔ (f = true → t.1 = 0) := by
  unfold shifts
  rw [mem_bindL]
  constructor
  · rintro ⟨u,hu,h⟩ rfl
    rcases List.mem_map.mp h with ⟨v,_,rfl⟩
    simpa using hu
  · intro h
    refine ⟨t.1,?_,List.mem_map.mpr ⟨t.2,mem_finRange _ _,rfl⟩⟩
    cases f
    · exact mem_finRange _ _
    · simp [h rfl]

def good (s : Bool × List P) : Bool :=
  s.2.length == 5 && isNodup s.2 && (orderedPairs s.2).all fun pq =>
    decide (pq.1 = pq.2) || (s.1 == decide (orbit pq.1.1 pq.2.1 ≥ 44))

set_option maxRecDepth 3000 in
theorem allgood : seeds.all good = true := by decide

theorem seed_ok (s : Bool × List P) (hs : s ∈ seeds) :
    (s.2.length = 5 ∧ Nodup s.2) ∧ ∀ pq ∈ orderedPairs s.2, pq.1 ≠ pq.2 →
      (s.1 = true ↔ orbit pq.1.1 pq.2.1 ≥ 44) := by
  have h := List.all_eq_true.mp allgood s hs
  simp only [good, Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨⟨h.1.1,nodup_of_isNodup _ h.1.2⟩,?_⟩
  intro pq hm hn
  have h' := List.all_eq_true.mp h.2 pq hm
  simp [hn] at h'
  rw [h',decide_eq_true_eq]

theorem block_eq (s : Bool × List P) (hs : s ∈ seeds) (x y : P) (hxy : x ≠ y) :
    (((shifts s.1).map fun t => s.2.map (act t)).filter
      (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
    ((offDiagPairs s.2).filter (fun pq => code pq.1 pq.2 == code x y)).length := by
  rw [filter_length_map]
  have ok := seed_ok s hs
  have ht : Nodup (shifts s.1) := by
    apply nodup_product
    · cases s.1
      · exact nodup_finRange _
      · simp [Nodup]
    · exact nodup_finRange _
  have hd := nodup_filter _ (nodup_orderedPairs ok.1.2)
    (r := fun pq => !(decide (pq.1.1 = pq.2.1) && pq.1.2.val == pq.2.2.val))
  let φ := fun t => (back t x, back t y)
  let ψ := fun pq : P × P => offset x y pq.1 pq.2
  have off : ∀ p q : P, (p,q) ∈ offDiagPairs s.2 ↔
      (p,q) ∈ orderedPairs s.2 ∧ p ≠ q := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    unfold offDiagPairs
    rw [List.mem_filter]
    by_cases h : a.val = c.val <;> simp [Fin.ext_iff,h]
  have forward : ∀ t ∈ shifts s.1, x ∈ s.2.map (act t) → y ∈ s.2.map (act t) →
      φ t ∈ offDiagPairs s.2 ∧ code (φ t).1 (φ t).2 = code x y ∧ ψ (φ t) = t := by
    intro t hm hx hy
    rcases List.mem_map.mp hx with ⟨p,hp,rfl⟩
    rcases List.mem_map.mp hy with ⟨q,hq,rfl⟩
    have hn : p ≠ q := fun e => hxy (congrArg (act t) e)
    have hb := mem_orderedPairs.mpr ⟨hp,hq⟩
    have aux := ok.2 (p,q) hb hn
    have hm' : orbit p.1 q.1 < 44 ∨ t.1 = 0 :=
      (Nat.lt_or_ge _ _).imp_right (fun h => (mem_shifts _ _).mp hm (aux.mpr h))
    have e := move_ok t p q hm'
    simp only [φ, ψ, back_act]
    exact ⟨(off _ _).mpr ⟨hb,hn⟩,e.1.symm,e.2⟩
  apply filter_length_bijection _ _ _ _ ht hd φ ψ
  · intro t hm h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨(forward t hm h.1 h.2).1,(beq_iff_eq _ _).mpr (forward t hm h.1 h.2).2.1⟩
  · rintro ⟨p,q⟩ hm h
    have ⟨hb,hn⟩ := (off _ _).mp hm
    have ⟨hp,hq⟩ := mem_orderedPairs.mp hb
    have e := move_to x y p q ((beq_iff_eq _ _).mp h)
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨(mem_shifts _ _).mpr (fun z => e.1 ((ok.2 _ hb hn).mp z)),
      List.mem_map.mpr ⟨p,hp,e.2.1⟩, List.mem_map.mpr ⟨q,hq,e.2.2⟩⟩
  · intro t hm h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact (forward t hm h.1 h.2).2.2
  · rintro ⟨p,q⟩ _ h
    have e := move_to x y p q ((beq_iff_eq _ _).mp h)
    have h1 := congrArg (back (offset x y p q)) e.2.1
    have h2 := congrArg (back (offset x y p q)) e.2.2
    rw [back_act] at h1 h2
    exact Prod.ext h1.symm h2.symm

def keys := (bindL seeds fun s => offDiagPairs s.2).map fun pq => code pq.1 pq.2
def want := (ascRangeAux 0 880).filter fun i => i%11 != 0

set_option maxRecDepth 4000 in
theorem sorted_keys : (msortFuel 10 keys == want) = true := by decide

set_option maxRecDepth 4000 in
theorem fill38 : IsLocalFill 38 blocks38 := by
  refine ⟨?_,?_,?_⟩
  · unfold blocks38
    rw [length_bindL]
    decide
  · intro b hb
    rcases mem_bindL.mp hb with ⟨s,hs,ht⟩
    rcases List.mem_map.mp ht with ⟨t,_,rfl⟩
    have hinj : ∀ p q, act t p = act t q → p = q := by
      intro p q e
      have h := congrArg (back t) e
      rwa [back_act,back_act] at h
    exact ⟨(List.length_map _ _).trans (seed_ok s hs).1.1,
      nodup_map_of_inj hinj (seed_ok s hs).1.2⟩
  · intro x y hne
    have he : (blocks38.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
        countNat keys (code x y) := by
      unfold blocks38 countNat keys
      rw [filter_length_map,filter_bindL,length_bindL,filter_bindL,length_bindL]
      exact foldr_add_eq_sum _ _ _ (fun s hs => block_eq s hs x y hne)
    have hn : Nodup want := nodup_filter _ _ (nodup_ascRangeAux 0 880)
    rw [he,← countNat_msortFuel 10,(beq_iff_eq _ _).mp sorted_keys,countNat_of_nodup hn]
    have hlt : code x y < 880 := by
      have := orbit_lt x.1 y.1
      have := (subMod 11 y.2 x.2).isLt
      unfold code
      omega
    have hm : code x y % 11 = (subMod 11 y.2 x.2).val := by
      unfold code
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (subMod 11 y.2 x.2).isLt]
    have hw : code x y ∈ want ↔ y.2 ≠ x.2 := by
      unfold want
      rw [List.mem_filter,mem_ascRangeAux,hm]
      simp [hlt,subMod_eq_zero_iff]
    by_cases h : x.2 = y.2
    · rw [if_neg (fun z => hw.mp z h.symm),if_pos h]
    · rw [if_pos (hw.mpr (Ne.symm h)),if_neg h]


def enc38 (p : Fin 38 × Fin 11) : Fin 418 :=
  ⟨11 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩

def dec38 (x : Fin 418) : Fin 38 × Fin 11 :=
  (⟨x.val / 11, by have := x.isLt; omega⟩, ⟨x.val % 11, Nat.mod_lt _ (by decide)⟩)

theorem enc38_dec38 (x : Fin 418) : enc38 (dec38 x) = x := by
  apply Fin.ext; dsimp [enc38, dec38]; omega

theorem dec38_enc38 (p : Fin 38 × Fin 11) : dec38 (enc38 p) = p := by
  rcases p with ⟨r, t⟩; have _ := r.isLt; have _ := t.isLt
  apply Prod.ext <;> apply Fin.ext <;> (dsimp [enc38, dec38]; omega)

theorem enc38_inj (p q : Fin 38 × Fin 11) (h : enc38 p = enc38 q) : p = q := by
  have := congrArg dec38 h; rw [dec38_enc38, dec38_enc38] at this; exact this

theorem enc38_mod11 (p : Fin 38 × Fin 11) : (enc38 p).val % 11 = p.2.val := by
  dsimp [enc38]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

theorem exists_5gdd_38 : ∃ B : List (List (Fin 418)), Is5GDD 38 B := by
  let F := blocks38
  refine ⟨F.map (fun b => b.map enc38), ?_, ?_, ?_⟩
  · rw [List.length_map]
    exact fill38.1
  · intro blk hblk
    rcases List.mem_map.mp hblk with ⟨b, hb, rfl⟩
    have ⟨hl, hnd⟩ := fill38.2.1 b hb
    exact ⟨by rw [List.length_map, hl], nodup_map_of_inj enc38_inj hnd⟩
  · intro x y hxy
    let px := dec38 x
    let py := dec38 y
    have hpx : enc38 px = x := enc38_dec38 x
    have hpy : enc38 py = y := enc38_dec38 y
    have hne : px ≠ py := fun h => hxy (by rw [← hpx, ← hpy, h])
    have he : x.val % 11 = y.val % 11 ↔ px.2 = py.2 := by
      rw [← hpx, ← hpy, enc38_mod11, enc38_mod11]
      exact ⟨Fin.ext, congrArg Fin.val⟩
    rw [filter_length_map]
    have hf : (fun b : List (Fin 38 × Fin 11) =>
        decide (x ∈ b.map enc38) && decide (y ∈ b.map enc38)) =
        (fun b => decide (px ∈ b) && decide (py ∈ b)) := by
      funext b
      rw [← hpx, ← hpy]
      simp only [mem_map_iff_of_inj enc38_inj]
    rw [hf]
    have hct := fill38.2.2 px py hne
    change (F.filter _).length = _ at hct
    rw [hct]
    by_cases h : px.2 = py.2
    · rw [if_pos h, if_pos (he.mpr h)]
    · rw [if_neg h, if_neg (mt he.mp h)]

#print axioms exists_5gdd_38

end GeminiVerify
