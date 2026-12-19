from pathlib import Path
import json
r = json.loads(Path("gdd_26_15.json").read_text())
seeds = r["base_blocks"]
assert len(seeds) == 36 and r["short_blocks"] == [[p + 78*i for i in range(5)] for p in range(2)]
left = {(p,d) for p in range(2) for d in range(390) if d%15 and d%78}
for row in seeds:
    assert len(row) == 5
    for i in range(5):
        for j in range(5):
            if i != j:
                left.remove((row[i] % 2, (row[j] - row[i]) % 390))
assert not left
cert = [[(0,0,0)]*390 for _ in range(2)]
for k, b in enumerate(seeds):
    for i,x in enumerate(b):
        for j,y in enumerate(b):
            if i != j:
                cert[x%2][(y-x)%390]=(k,i,j)
def table(arr, f=str):
    if len(arr)<=10:
        return "[" + ",".join(f(a) for a in arr) + "]"
    return "[\n  " + ",\n  ".join(",".join(f(a) for a in arr[i:i+10]) for i in range(0,len(arr),10)) + "]"
Path("Verify26.lean").write_text(r"""
-- Lean 4.9.0, core only. Directed differences for type 26^15.
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def rows : List (List Nat) := SEEDS
def inv : List (List (Nat × Nat × Nat)) := CERT

def base (r i : Nat) := (rows.getD r []).getD i 0
def lookup (p d : Nat) := (inv.getD p []).getD d (0,0,0)
def delta (x y : Nat) := (390 + y - x) % 390
def regular (_p d : Nat) : Bool := d % 15 != 0 && d % 78 != 0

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
  x < 390 && (i == j || (regular (x%2) d && lookup (x%2) d == (r,i,j)))

def backward (p d : Nat) : Bool :=
  let (r,i,j) := lookup p d
  !regular p d || (r < 36 && i < 5 && j < 5 && i != j &&
    base r i % 2 == p && delta (base r i) (base r j) == d)

theorem certified1 :
    every (fun r => every (fun i => every (forward r i) 5) 5) 36 = true := by decide
theorem certified2 : every (fun p => every (backward p) 390) 2 = true := by decide
#print axioms certified1
#print axioms certified2
theorem bound {r i : Nat} (hr : r < 36) (hi : i < 5) : base r i < 390 := by
  have h := extract (extract (extract certified1 hr) hi) hi
  simp [forward] at h
  exact h

theorem direct {r i j : Nat} (hr : r < 36) (hi : i < 5) (hj : j < 5) (ne : i ≠ j) :
    regular (base r i % 2) (delta (base r i) (base r j)) = true ∧
    lookup (base r i % 2) (delta (base r i) (base r j)) = (r,i,j) := by
  have h := extract (extract (extract certified1 hr) hi) hj
  simp [forward, ne] at h
  exact h.2

theorem reverseKey {p d : Nat} (hp : p < 2) (hd : d < 390) (good : regular p d = true) :
    ∃ r i j, r < 36 ∧ i < 5 ∧ j < 5 ∧ i ≠ j ∧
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

abbrev Label := Sum (Fin 36 × Fin 195) (Fin 78)
def entry : Label → Fin 5 → Nat
  | .inl (r,t), i => (base r.val i.val + 2*t.val) % 390
  | .inr t, i => t.val + 78*i.val

theorem below (b : Label) (i : Fin 5) : entry b i < 390 := by
  cases b with
  | inl rt => exact Nat.mod_lt _ (by decide)
  | inr t => simp [entry]; omega

theorem shift {a b t : Nat} (ha : a < 390) (hb : b < 390) :
    (a+2*t)%390%2 = a%2 ∧
    delta ((a+2*t)%390) ((b+2*t)%390) = delta a b := by
  unfold delta
  omega

theorem sig {r : Fin 36} {t : Fin 195} {i j : Fin 5} (ne : i ≠ j)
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

theorem shortKey {t : Fin 78} {x y : Nat} (h : Meets x y (.inr t)) :
    regular (x%2) (delta x y) = false ∧ x % 78 = t.val := by
  obtain ⟨i,j,hx,hy⟩ := h
  simp only [entry] at hx hy
  have hd : delta x y % 78 = 0 := by unfold delta; omega
  simp [regular, hd]
  omega

theorem fullKey {r : Fin 36} {t : Fin 195} {x y : Nat} (ne : x ≠ y)
    (h : Meets x y (.inl (r,t))) :
    regular (x%2) (delta x y) = true ∧
    ∃ i j : Fin 5, lookup (x%2) (delta x y) = (r.val,i.val,j.val) ∧
    (base r.val i.val + 2*t.val) % 390 = x := by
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

theorem cover {x y : Nat} (hx : x < 390) (hy : y < 390) (ne : x%15 ≠ y%15) :
    ∃ b, Meets x y b := by
  by_cases good : regular (x%2) (delta x y) = true
  · obtain ⟨r,i,j,hr,hi,hj,_,hp,hd⟩ :=
      reverseKey (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) good
    have ha := bound hr hi
    have hb := bound hr hj
    let t := (390 + x - base r i) % 390 / 2
    have ht : t < 195 := by simp only [t]; omega
    refine ⟨.inl (⟨r,hr⟩, ⟨t,ht⟩), ⟨i,hi⟩, ⟨j,hj⟩, ?_, ?_⟩
    · simp only [entry, t]; omega
    · simp only [entry, t]; unfold delta at hd; omega
  · simp [regular, delta] at good
    refine ⟨.inr ⟨x%78,by omega⟩, ⟨x/78,by omega⟩, ⟨y/78,by omega⟩, ?_, ?_⟩
    · simp only [entry]; omega
    · simp only [entry]; omega

-- Labels give 36 * 195 + 78 blocks. Each has five positions.
-- Teams are residues modulo 15, each with the 26 points a + 15*k.
theorem teamSize (a : Fin 15) :
    (∀ k : Fin 26, a.val + 15*k.val < 390 ∧ (a.val + 15*k.val)%15 = a.val) ∧
    (∀ x : Fin 390, x.val%15 = a.val →
      ∃ k : Fin 26, x.val = a.val + 15*k.val ∧
      ∀ l : Fin 26, x.val = a.val + 15*l.val → l = k) := by
  constructor
  · intro k; omega
  · intro x h
    refine ⟨⟨x.val/15,by omega⟩, ?_, ?_⟩
    · simp; omega
    · intro l hl; apply Fin.ext; change l.val = x.val / 15; omega

theorem design26 :
    (∀ b i, entry b i < 390) ∧
    (∀ b i j, i ≠ j → entry b i % 15 ≠ entry b j % 15) ∧
    (∀ x y : Fin 390, x.val % 15 ≠ y.val % 15 →
      ∃ b, Meets x.val y.val b ∧ ∀ c, Meets x.val y.val c → c = b) := by
  refine ⟨below, different, ?_⟩
  intro x y ne
  obtain ⟨b,h⟩ := cover x.isLt y.isLt ne
  exact ⟨b,h,fun c hc => atMost (by omega) c b hc h⟩

#print axioms teamSize
#print axioms design26
""".replace("SEEDS",table(seeds)).replace("CERT",table(cert,table)), encoding="utf8", newline="\n")

