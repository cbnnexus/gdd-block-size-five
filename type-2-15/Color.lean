import Lean

/- Lean 4.9.0, no packages. Orthogonal families, by deleting one
   pivot coordinate at a time. All field calculations are in Fin 5. -/
/- Main results near the end of the file
   * Packing gives the input conditions on a 0/1 incidence matrix.
   * sizeBound proves at most 42 blocks and degree 7 at equality.
   * packingColors produces the mate pairs and the mod-five relation.
   * shapeBound, localRows and ordered give profile constraints.
   No claim of exhaustive enumeration is made here. -/
namespace Coloring
abbrev K := Fin 5
abbrev V (α : Type) := α → K
variable {α : Type} {n m : Nat}

theorem az : ∀ a : K, a + 0 = a := by decide
theorem za : ∀ a : K, 0 + a = a := by decide
theorem mz : ∀ a : K, a * 0 = 0 := by decide
theorem zm : ∀ a : K, 0 * a = 0 := by decide
theorem mo : ∀ a : K, a * 1 = a := by decide
theorem om : ∀ a : K, 1 * a = a := by decide
theorem ac : ∀ a b c : K, a + (b + c) = b + (a + c) := by decide
theorem aa : ∀ a b c : K, (a+b)+c = a+(b+c) := by decide
theorem mc : ∀ a b : K, a*b = b*a := by decide
theorem ma : ∀ a b c : K, (a*b)*c = a*(b*c) := by decide
theorem md : ∀ a b c : K, a*(b+c) = a*b + a*c := by decide
theorem dm : ∀ a b c : K, (a+b)*c = a*c + b*c := by decide
theorem shuffle (a b c d : K) : a+b+(c+d) = a+c+(b+d) := by
  rw [aa, ac b, ← aa]
theorem cancel : ∀ a b : K, a ≠ 0 → b*a = 0 → b = 0 := by decide
theorem solve : ∀ a b : K, a ≠ 0 → b + (4*b*a*a*a)*a = 0 := by decide

def total (L : List α) (f : V α) : K :=
  L.foldr (fun i s => f i + s) 0
theorem tn (f : V α) : total [] f = 0 := rfl
theorem tc (p : α) (L : List α) (f : V α) :
    total (p::L) f = f p + total L f := rfl
theorem tsum (L : List α) (f g : V α) :
    total L (fun i => f i + g i) = total L f + total L g := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [tc, ih, tc, tc, shuffle]
theorem tscale (L : List α) (a : K) (f : V α) :
    total L (fun i => a * f i) = a * total L f := by
  induction L with
  | nil => rw [tn, tn, mz]
  | cons p L ih => rw [tc, ih, tc, md]
theorem tz (L : List α) (f : V α) (h : ∀ i, i ∈ L → f i = 0) :
    total L f = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [tc, h p (by simp), za]
    exact ih (fun i hi => h i (List.mem_cons.mpr (.inr hi)))

def dot (L : List α) (x y : V α) := total L (fun i => x i * y i)
theorem sym (L : List α) (x y : V α) : dot L x y = dot L y x := by
  unfold dot
  exact congrArg (total L) (funext fun i => mc _ _)
theorem lin (L : List α) (x y z : V α) (a : K) :
    dot L (fun i => x i + a * y i) z = dot L x z + a * dot L y z := by
  unfold dot
  simp only [dm, ma a]
  rw [tsum, tscale]
theorem dotz (L : List α) (x y : V α) (h : ∀ i, i ∈ L → x i = 0) :
    dot L x y = 0 := tz _ _ (fun i hi => by rw [h i hi, zm])

def head {β : Type} (a : β) (f : Fin n → β) : Fin (n+1) → β :=
  Fin.cases a f
def mix : {n : Nat} → (Fin n → V α) → V (Fin n) → V α
  | 0, _, _ => fun _ => 0
  | _+1, A, c => fun i => c 0 * A 0 i + mix (fun j => A j.succ) (fun j => c j.succ) i
theorem step (A : Fin (n+1) → V α) (c : V (Fin (n+1))) (i : α) :
    mix A c i = c 0 * A 0 i + mix (fun j => A j.succ) (fun j => c j.succ) i := by
  rw [mix]
theorem mix0 (A : Fin n → V α) (i : α) : mix A (fun _ => 0) i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step, zm, za, ih]
theorem mixDot (L : List α) (A : Fin n → V α) (c : V (Fin n)) (z : V α) :
    dot L (mix A c) z = mix (fun j (_ : Unit) => dot L (A j) z) c () := by
  induction n with
  | zero => exact dotz _ _ _ (fun _ _ => rfl)
  | succ n ih =>
    rw [step, ← ih, mix]
    unfold dot
    simp only [dm, ma (c 0)]
    rw [tsum, tscale]

def Free (L : List α) (A : Fin n → V α) : Prop :=
  ∀ c, (∀ i, i ∈ L → mix A c i = 0) → ∀ j, c j = 0
def Orth (L : List α) (A : Fin n → V α) (B : Fin m → V α) : Prop :=
  ∀ i j, dot L (A i) (B j) = 0

theorem mixRank (A : Fin n → V α) (v : V α) (t c : V (Fin n)) (i : α) :
    mix (fun j k => A j k + t j * v k) c i =
      (mix (fun j (_ : Unit) => t j) c ()) * v i + mix A c i := by
  induction n with
  | zero => change (0:K) = 0 * v i + 0; rw [zm, za]
  | succ n ih =>
    rw [step, step (fun j (_ : Unit) => t j), step A, ih, md, dm, ma (c 0), shuffle]
    rw [ac, ← aa, ac, aa, ac (c 0 * A 0 i)]

theorem splitAtPivot {p : α} {L : List α} (hp : p ∈ L) :
    ∃ R : List α, R.length + 1 = L.length ∧
      (∀ i, i ∈ L ↔ i = p ∨ i ∈ R) ∧
      (∀ f, total L f = f p + total R f) := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst a
      exact ⟨L,rfl,fun _ => List.mem_cons,fun _ => rfl⟩
    obtain ⟨R,hr,hm,ht⟩ := ih h
    refine ⟨a::R, by simp [hr], ?_, ?_⟩
    · intro i
      rw [List.mem_cons, hm, List.mem_cons, or_left_comm]
    · intro f
      rw [tc, ht, tc, ac]

theorem mixZeroAt (D : Fin n → V α) (d : V (Fin n)) (p : α)
    (h : ∀ u, D u p = 0) : mix D d p = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step, h, mz, za, ih _ _ (fun u => h u.succ)]

/- Remove a coordinate where the first row of A is nonzero.
   Pivot that row out of the remaining rows of A before projecting.
   B stays independent after projection because a vector supported
   only at the pivot cannot be perpendicular to that first row. -/
theorem pivot {L : List α} {A : Fin (n+1) → V α} {B : Fin m → V α}
    (ha : Free L A) (hb : Free L B) (hab : Orth L A B) :
    ∃ (R : List α) (C : Fin n → V α), R.length + 1 = L.length ∧
      Free R C ∧ Free R B ∧ Orth R C B := by
  have ex : ∃ p, p ∈ L ∧ A 0 p ≠ 0 := by
    apply Classical.byContradiction
    intro h
    have eq := ha (head 1 (fun _ => 0)) (by
      intro i hi
      rw [step]
      change 1 * A 0 i + mix _ (fun _ => 0) i = 0
      rw [om, mix0, az]
      exact Classical.byContradiction fun hn => h ⟨i,hi,hn⟩) 0
    exact (by decide : (1:K) ≠ 0) eq
  obtain ⟨p,hp,hn⟩ := ex
  obtain ⟨R,hr,hm,ht⟩ := splitAtPivot hp
  let t := fun j : Fin n => 4*A j.succ p*A 0 p*A 0 p*A 0 p
  let C := fun (j : Fin n) (k : α) => A j.succ k + t j * A 0 k
  have cp (j : Fin n) : C j p = 0 := solve _ _ hn
  refine ⟨R,C,hr,?_,?_,?_⟩
  · intro c hc j
    let a := mix (fun i (_ : Unit) => t i) c ()
    apply ha (head a c) _ j.succ
    intro i hi
    rw [step]
    change a * A 0 i + mix (fun k : Fin n => A k.succ) c i = 0
    rw [← mixRank]
    rcases (hm i).mp hi with h | h
    · subst i
      exact mixZeroAt C c p cp
    · exact hc i h
  · intro c hc j
    apply hb c _ j
    intro i hi
    rcases (hm i).mp hi with h | h
    · subst i
      have z : dot L (mix B c) (A 0) = 0 := by
        rw [mixDot]
        have eq : (fun j (_ : Unit) => dot L (B j) (A 0)) = (fun _ _ => 0) :=
          funext fun j => funext fun _ => (sym _ _ _).trans (hab 0 j)
        rw [eq]
        exact mixZeroAt _ _ _ (fun _ => rfl)
      unfold dot at z
      rw [ht, tz R _ (fun k hk => by rw [hc k hk, zm]), az] at z
      exact cancel _ _ hn z
    · exact hc i h
  · intro i j
    have h : dot L (C i) (B j) = 0 := by
      dsimp only [C]
      rw [lin, hab, hab, mz, za]
    unfold dot at h
    rw [ht, cp, zm, za] at h
    exact h

theorem dimension {L : List α} {A : Fin n → V α} {B : Fin m → V α}
    (ha : Free L A) (hb : Free L B) (hab : Orth L A B) : n+m ≤ L.length := by
  suffices aux : ∀ k, ∀ {L : List α}, L.length = k →
      ∀ {n m : Nat} {A : Fin n → V α} {B : Fin m → V α},
      Free L A → Free L B → Orth L A B → n+m ≤ k from aux _ rfl ha hb hab
  intro k
  induction k using Nat.strongInductionOn with
  | ind k ih =>
    intro L hl n m A B ha hb hab
    cases n with
    | succ n =>
      obtain ⟨R,C,hr,hc,hb',hcb⟩ := pivot ha hb hab
      have h := ih R.length (by omega) rfl hc hb' hcb
      omega
    | zero =>
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨R,C,hr,hc,ha',hca⟩ := pivot hb ha
          (fun i j => (sym _ _ _).trans (hab j i))
        have h := ih R.length (by omega) rfl hc ha' hca
        omega

def Perp (L : List α) (z : V α) (A : Fin n → V α) := ∀ i, dot L z (A i) = 0
def Diag (L : List α) (D : Fin m → V α) :=
  (∀ j, dot L (D j) (D j) ≠ 0) ∧ ∀ i j, i ≠ j → dot L (D i) (D j) = 0

theorem prepend {L : List α} {A : Fin n → V α} {v : V α}
    (ha : Free L A) (hv : dot L v v ≠ 0) (hp : Perp L v A) :
    Free L (head v A) := by
  intro c h
  let d := fun j : Fin n => c j.succ
  have h' (i : α) (hi : i ∈ L) : c 0 * v i + mix A d i = 0 := by
    specialize h i hi
    rw [step] at h
    exact h
  have z : dot L (fun i => mix A d i + c 0 * v i) v = 0 :=
    dotz _ _ _ (fun i hi => by
      rw [show ∀ a b : K, a+b = b+a by decide]
      exact h' i hi)
  rw [lin, mixDot] at z
  have ez : mix (fun j (_ : Unit) => dot L (A j) v) d () = 0 :=
    mixZeroAt _ _ _ (fun j => (sym _ _ _).trans (hp j))
  rw [ez, za] at z
  have u := cancel _ _ hv z
  rw [Fin.forall_fin_succ]
  exact ⟨u, ha d (fun i hi => by
    have y := h' i hi
    rwa [u, zm, za] at y)⟩

theorem extend {L : List α} {A : Fin n → V α} {D : Fin m → V α}
    (ha : Free L A) (hd : Diag L D) (had : Orth L A D) :
    ∃ C : Fin (n+m) → V α, Free L C ∧
        ∀ z, Perp L z A → Perp L z D → Perp L z C := by
  induction m with
  | zero => exact ⟨A,ha,fun _ h _ => h⟩
  | succ m ih =>
    let E := fun i : Fin m => D i.succ
    have he : Diag L E := ⟨fun i => hd.1 i.succ,
      fun i j h => hd.2 _ _ (fun heq => h (Fin.succ_inj.mp heq))⟩
    obtain ⟨C,hc,hz⟩ := ih he (fun i j => had i j.succ)
    have hp : Perp L (D 0) C := hz _
      (fun i => (sym _ _ _).trans (had i 0))
      (fun i => hd.2 _ _ (Ne.symm (Fin.succ_ne_zero i)))
    refine ⟨head (D 0) C,prepend hc (hd.1 0) hp,?_⟩
    intro z za zd
    exact (Fin.forall_fin_succ (n:=n+m)).mpr ⟨zd 0,hz z za (fun i => zd i.succ)⟩

theorem addDiag {L : List α} {D : Fin m → V α} {v : V α}
    (hd : Diag L D) (hv : dot L v v ≠ 0) (hp : Perp L v D) :
    Diag L (head v D) := by
  constructor
  · exact Fin.forall_fin_succ.mpr ⟨hv,fun i => hd.1 i⟩
  · rw [Fin.forall_fin_succ]
    constructor
    · rw [Fin.forall_fin_succ]
      exact ⟨fun h => False.elim (h rfl),fun i _ => hp i⟩
    · intro i
      rw [Fin.forall_fin_succ]
      exact ⟨fun _ => (sym _ _ _).trans (hp i),
        fun j h => hd.2 i j (fun heq => h (congrArg Fin.succ heq))⟩

/- If the n rows of A were free, adjoining m perpendicular rows
   with diagonal nonsingular Gram matrix would give n+m independent
   rows perpendicular to A. This requires at least 2*n+m columns. -/
theorem dependence {L : List α} {A : Fin n → V α} {D : Fin m → V α}
    (h : L.length < n+(n+m)) (hd : Diag L D) (had : Orth L A D) (haa : Orth L A A) :
    ∃ c, (∀ i, i ∈ L → mix A c i = 0) ∧ ∃ j, c j ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  have ha : Free L A := fun c hc j =>
    Classical.byContradiction (fun hj => hn ⟨c,hc,j,hj⟩)
  obtain ⟨C,hc,hz⟩ := extend ha hd had
  have hac : Orth L A C := fun i => hz _ (haa i) (had i)
  exact Nat.not_le_of_lt h (dimension ha hc hac)

/- Two rows X i and Y i per group, indexed by blocks. -/
abbrev G := Fin 15
def ones (_ : α) : K := 1
def plus (x y : V α) (a : K) : V α := fun i => x i + a*y i
theorem left (L : List α) (x y z : V α) (a : K) :
    dot L (plus x y a) z = dot L x z + a * dot L y z := lin _ _ _ _ _
theorem right (L : List α) (x y z : V α) (a : K) :
    dot L z (plus x y a) = dot L z x + a * dot L z y := by
  rw [sym, left, sym L x z, sym L y z]

structure Incidence (L : List α) (X Y : G → V α) : Prop where
  len : L.length = 42
  xx : ∀ i j, dot L (X i) (X j) = if i=j then 2 else 1
  yy : ∀ i j, dot L (Y i) (Y j) = if i=j then 2 else 1
  xy : ∀ i j, dot L (X i) (Y j) = if i=j then 0 else 1
  xu : ∀ i, dot L (X i) ones = 2
  yu : ∀ i, dot L (Y i) ones = 2

theorem unitNorm (L : List α) : dot L ones ones = Fin.ofNat L.length (n:=4) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold dot at *
    rw [tc, ih]
    apply Fin.ext
    simp only [ones, om, Fin.add_def, Fin.ofNat, List.length_cons]
    omega

def sums (X Y : G → V α) (i : G) := plus (X i) (Y i) 1
def diffs (X Y : G → V α) (i : G) := plus (X i) (Y i) 4
def radical (S : G → V α) (j : Fin 13) := plus (S j.succ.succ) (S 0) 4

/- S i and D i are the sum and difference of the two rows in group i.
   The 17 extra rows are D 0 through D 14, S 0, and ones - S 0.
   Use just S j - S 0 for j = 2,...,14 so that the dependence gives
   color zero at group 1 and some nonzero color elsewhere. -/
theorem relation {L : List α} {X Y : G → V α} (h : Incidence L X Y) :
    ∃ c, (∀ i, i ∈ L → mix (radical (sums X Y)) c i = 0) ∧ ∃ j, c j ≠ 0 := by
  let S := sums X Y
  let D := diffs X Y
  have yx (i j : G) : dot L (Y i) (X j) = if i=j then 0 else 1 := by
    rw [sym, h.xy]
    by_cases e : i=j
    · rw [if_pos e.symm, if_pos e]
    · rw [if_neg (Ne.symm e), if_neg e]
  have ss (i j : G) : dot L (S i) (S j) = 4 := by
    simp only [S,sums,left,right,h.xx,h.yy,h.xy,yx]
    by_cases e : i=j <;> simp only [e, if_true, if_false] <;> decide
  have sd (i j : G) : dot L (S i) (D j) = 0 := by
    simp only [S,D,sums,diffs,left,right,h.xx,h.yy,h.xy,yx]
    by_cases e : i=j <;> simp only [e, if_true, if_false] <;> decide
  have dd (i j : G) : dot L (D i) (D j) = if i=j then 4 else 0 := by
    simp only [D,diffs,left,right,h.xx,h.yy,h.xy,yx]
    by_cases e : i=j <;> simp only [e, if_true, if_false] <;> decide
  have su (i : G) : dot L (S i) ones = 4 := by
    simp only [S,sums,left,h.xu,h.yu]
    decide
  have du (i : G) : dot L (D i) ones = 0 := by
    simp only [D,diffs,left,h.xu,h.yu]
    decide
  have uu : dot L ones ones = 2 := by rw [unitNorm, h.len]; rfl
  have d : Diag L D := by
    constructor
    · intro i; rw [dd, if_pos rfl]; decide
    · intro i j e; rw [dd, if_neg e]
  have d' := addDiag (v:=S 0) d (by rw [ss]; decide) (sd 0)
  let w := plus (ones : V α) (S 0) 4
  have ww : dot L w w ≠ 0 := by
    dsimp only [w]
    rw [left, right, right, uu, sym L ones (S 0), su, ss]; decide
  have wp : Perp L w (head (S 0) D) := by
    exact Fin.forall_fin_succ.mpr ⟨by
      change dot L (plus ones (S 0) 4) (S 0) = 0
      rw [left, sym L ones _, su, ss]; decide,
      fun i => by
        change dot L (plus ones (S 0) 4) (D i) = 0
        rw [left, sym L ones _, du, sd]; decide⟩
  have de := addDiag d' ww wp
  apply dependence (D:=head w (head (S 0) D)) (by rw [h.len]; decide) de
  · intro i
    have rs (j : G) : dot L (radical S i) (S j) = 0 := by
      unfold radical; rw [left, ss, ss]; decide
    have ru : dot L (radical S i) ones = 0 := by
      unfold radical; rw [left, su, su]; decide
    exact Fin.forall_fin_succ.mpr ⟨by
      change dot L (radical S i) (plus ones (S 0) 4) = 0
      rw [right, ru, rs]; decide,
      Fin.forall_fin_succ.mpr ⟨rs 0,fun j => by
        change dot L (plus (S i.succ.succ) (S 0) 4) (D j) = 0
        rw [left, sd, sd]; decide⟩⟩
  · intro i j
    change dot L (radical S i) (radical S j) = 0
    simp only [radical,left,right,ss]
    decide

def scalarSum (c : V (Fin n)) := mix (fun _ (_ : Unit) => 1) c ()
theorem scalarStep (c : V (Fin (n+1))) :
    scalarSum c = c 0 + scalarSum (fun j => c j.succ) := by
  unfold scalarSum
  rw [step, mo]

/-- Given just the dot-product counts modulo 5, obtain a nonconstant
    group coloring summing to zero on the groups and on every block. -/
theorem forced {L : List α} {X Y : G → V α} (h : Incidence L X Y) :
    ∃ y : V G, (∃ i j, y i ≠ y j) ∧ scalarSum y = 0 ∧
      ∀ b, b ∈ L → mix (sums X Y) y b = 0 := by
  obtain ⟨c,hc,j,hj⟩ := relation h
  let y : V G := head (4 * scalarSum c) (head 0 c)
  refine ⟨y,⟨j.succ.succ,1,hj⟩,?_,?_⟩
  · rw [scalarStep, scalarStep]
    change 4 * scalarSum c + (0 + scalarSum c) = 0
    exact (by decide : ∀ x : K, 4*x + (0+x) = 0) _
  · intro b hb
    specialize hc b hb
    let S := sums X Y
    rw [step, step]
    change (4 * scalarSum c) * S 0 b + (0 * S 1 b +
      mix (fun i : Fin 13 => S i.succ.succ) c b) = 0
    rw [zm, za]
    have eq : mix (fun _ : Fin 13 => fun _ : Unit => (4:K)) c () = 4 * scalarSum c := by
      suffices e : ∀ {n : Nat} (u : V (Fin n)),
          mix (fun _ : Fin n => fun _ : Unit => (4:K)) u () = 4 * scalarSum u from e c
      intro n u
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [step, ih, scalarStep, md, mc (u 0)]
    rw [← eq, ← mixRank]
    exact hc


/- Work over the natural numbers to retain the extra factor of 5
   in the squared norm of the block totals. -/
abbrev W (α : Type) := α → Nat
def rem5 (x : Nat) : K := Fin.ofNat x
def red (x : W α) : V α := fun b => rem5 (x b)
theorem radd (x y : Nat) : rem5 (x+y) = rem5 x + rem5 y := by
  apply Fin.ext
  exact Nat.add_mod x y 5
theorem rmul (x y : Nat) : rem5 (x*y) = rem5 x * rem5 y := by
  apply Fin.ext
  exact Nat.mul_mod x y 5

def inner (L : List α) (x y : W α) := L.foldr (fun i s => x i * y i + s) 0
theorem inn (p : α) (L : List α) (x y : W α) :
    inner (p::L) x y = x p * y p + inner L x y := rfl
theorem flip (L : List α) (x y : W α) : inner L x y = inner L y x := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [inn, inn, Nat.mul_comm (x p), ih]
theorem scale (L : List α) (x y z : W α) (a : Nat) :
    inner L (fun i => a*x i + y i) z = a * inner L x z + inner L y z := by
  induction L with
  | nil => exact (by change 0 = a*0 + 0; rw [Nat.mul_zero])
  | cons p L ih =>
    rw [inn, inn p L, inn p L, ih, Nat.add_mul, Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
theorem reduceDot (L : List α) (x y : W α) :
    dot L (red x) (red y) = rem5 (inner L x y) := by
  unfold dot
  induction L with
  | nil => rfl
  | cons p L ih => rw [tc, inn, radd, rmul, ih]; rfl
def combine : {n : Nat} → (Fin n → W α) → V (Fin n) → W α
  | 0, _, _ => fun _ => 0
  | _+1, A, c => fun i => (c 0).val * A 0 i +
    combine (fun j => A j.succ) (fun j => c j.succ) i

theorem reduceComb (A : Fin n → W α) (c : V (Fin n)) (i : α) :
    rem5 (combine A c i) = mix (fun j => red (A j)) c i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step, combine, radd, rmul, ih]
    have eq : rem5 (c 0).val = c 0 := Fin.ext (Nat.mod_eq_of_lt (c 0).isLt)
    rw [eq]; rfl

def weight (c : V (Fin n)) := combine (fun _ (_ : Unit) => 1) c ()
theorem ws (c : V (Fin (n+1))) :
    weight c = (c 0).val + weight (fun j => c j.succ) := by
  unfold weight
  rw [combine, Nat.mul_one]

def square : {n : Nat} → V (Fin n) → Nat
  | 0, _ => 0
  | _+1, c => (c 0).val * (c 0).val + square (fun j => c j.succ)
theorem emptyInner (L : List α) (z : W α) :
    inner L (fun _ => 0) z = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [inn, Nat.zero_mul, Nat.zero_add, ih]
theorem cross (L : List α) (A : Fin n → W α) (c : V (Fin n)) (z : W α)
    (h : ∀ i, inner L (A i) z = 4) :
    inner L (combine A c) z = 4 * weight c := by
  induction n with
  | zero => exact (emptyInner _ _).trans (by rfl)
  | succ n ih =>
    rw [combine, scale, h, ih _ _ (fun i => h i.succ), ws, Nat.mul_add, Nat.mul_comm _ 4]

theorem algebra (a s q : Nat) :
    a*(a*14+4*s)+(a*(4*s)+(10*q+4*s*s)) =
    10*(a*a+q)+4*(a+s)*(a+s) := by
  rw [show (14:Nat) = 10+4 by rfl]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  omega

/- The group rows have Gram matrix 10I + 4J over the integers.
   Expand the square of their weighted sum, one group at a time. -/
theorem gram (L : List α) (A : Fin n → W α) (c : V (Fin n))
    (h : ∀ i j, inner L (A i) (A j) = if i=j then 14 else 4) :
    inner L (combine A c) (combine A c) = 10 * square c + 4 * weight c * weight c := by
  induction n with
  | zero => exact (emptyInner _ _).trans (by rfl)
  | succ n ih =>
    let B := fun i : Fin n => A i.succ
    let d := fun i : Fin n => c i.succ
    have e := ih B d (fun i j => by
      dsimp only [B]
      rw [h]; simp only [Fin.succ_inj])
    have f := cross L B d (A 0) (fun i => by
      dsimp only [B]
      rw [h,if_neg (Fin.succ_ne_zero i)])
    rw [combine, scale, flip L (A 0), scale, flip L (combine _ _) (fun i => (c 0).val * A 0 i + combine B d i), scale, h, if_pos rfl]
    change (c 0).val * ((c 0).val * 14 + inner L (combine B d) (A 0)) +
        ((c 0).val * inner L (A 0) (combine B d) + inner L (combine B d) (combine B d)) = _
    rw [flip L (A 0), f, e, ws, square]
    exact algebra _ _ _

def groupRow (X Y : G → W α) (i : G) : W α := fun b => X i b + Y i b

/-- Integer counts implied by a 42-block design, in mate-pair order.
    The inner products count common blocks. -/
structure Counts (L : List α) (X Y : G → W α) : Prop where
  len : L.length = 42
  xx : ∀ i j, inner L (X i) (X j) = if i=j then 7 else 1
  yy : ∀ i j, inner L (Y i) (Y j) = if i=j then 7 else 1
  xy : ∀ i j, inner L (X i) (Y j) = if i=j then 0 else 1
  xu : ∀ i, inner L (X i) (fun _ => 1) = 7
  yu : ∀ i, inner L (Y i) (fun _ => 1) = 7

theorem modCounts {L : List α} {X Y : G → W α} (h : Counts L X Y) :
    Incidence L (fun i => red (X i)) (fun i => red (Y i)) := by
  constructor
  · exact h.len
  · intro i j; rw [reduceDot,h.xx]; split <;> rfl
  · intro i j; rw [reduceDot,h.yy]; split <;> rfl
  · intro i j; rw [reduceDot,h.xy]; split <;> rfl
  · intro i
    change dot L (red (X i)) (red (fun _ => 1)) = 2
    rw [reduceDot,h.xu]; rfl
  · intro i
    change dot L (red (Y i)) (red (fun _ => 1)) = 2
    rw [reduceDot,h.yu]; rfl

theorem iadd (L : List α) (x y z : W α) :
    inner L (fun i => x i + y i) z = inner L x z + inner L y z := by
  simpa only [Nat.one_mul] using scale L x y z 1

theorem grouped {L : List α} {X Y : G → W α} (h : Counts L X Y) (i j : G) :
    inner L (groupRow X Y i) (groupRow X Y j) = if i=j then 14 else 4 := by
  unfold groupRow
  rw [iadd,flip L (X i),flip L (Y i),iadd,iadd,flip L (Y j) (X i),
      h.xx,h.yy,h.xy,h.xy]
  by_cases e : i=j
  · simp only [if_pos e, if_pos e.symm]
  · simp only [if_neg e, if_neg (Ne.symm e)]

theorem divisible (x : Nat) (hx : rem5 x = 0) : ∃ k, x = 5*k := by
  have h : x % 5 = 0 := congrArg Fin.val hx
  exact ⟨x/5, by omega⟩

theorem inner25 (L : List α) (x : W α) (hx : ∀ i, i ∈ L → rem5 (x i) = 0) :
    ∃ k, inner L x x = 25*k := by
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons p L ih =>
    obtain ⟨k, hk⟩ := ih fun i hi => hx i (List.mem_cons.mpr (.inr hi))
    obtain ⟨a, ha⟩ := divisible _ (hx p (by simp))
    refine ⟨a*a+k,?_⟩
    rw [inn,ha,hk,Nat.mul_add,show (25:Nat) = 5*5 by rfl]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem modZero {a : Nat} (h : rem5 a = 0) : a % 5 = 0 := congrArg Fin.val h

theorem fifth {q s k : Nat} (h : rem5 s = 0) (hk : 10*q+4*s*s = 25*k) : q%5 = 0 := by
  obtain ⟨t,ht⟩ := divisible _ h
  rw [ht] at hk
  have e : 4*(5*t)*(5*t) = 100*(t*t) := by
    rw [show (100:Nat) = 4*5*5 by rfl]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [e] at hk
  omega

theorem wtReduce (c : V (Fin n)) : rem5 (weight c) = scalarSum c :=
  reduceComb (fun _ (_ : Unit) => 1) c ()

/-- Nonconstant colors in {0,...,4}, with the two global congruences
    and the zero-sum condition on each block used in profiles.py. -/
theorem coloring {L : List α} {X Y : G → W α} (h : Counts L X Y) :
    ∃ y : V G, (∃ i j, y i ≠ y j) ∧ weight y % 5 = 0 ∧ square y % 5 = 0 ∧
      ∀ b, b ∈ L → combine (groupRow X Y) y b % 5 = 0 := by
  obtain ⟨y,hn,hs,hb⟩ := forced (modCounts h)
  have wz : rem5 (weight y) = 0 := (wtReduce y).trans hs
  have bz (b : α) (hmem : b ∈ L) : rem5 (combine (groupRow X Y) y b) = 0 := by
    have eq : (fun j => red (groupRow X Y j)) =
        sums (fun j => red (X j)) (fun j => red (Y j)) := by
      funext j i
      simp only [red,groupRow,radd,sums,plus,om]
    rw [reduceComb,eq,hb b hmem]
  refine ⟨y,hn,modZero wz,?_,fun b m => modZero (bz b m)⟩
  obtain ⟨k,hk⟩ := inner25 _ _ bz
  rw [gram _ _ _ (grouped h)] at hk
  exact fifth wz hk


/- Return to packings with no preassigned groups. P lists the points,
   L lists the block positions. A p b is a zero or one. -/
variable {β : Type}

def count (P : List β) (f : W β) := P.foldr (fun p s => f p + s) 0
theorem cn (f : W β) : count [] f = 0 := rfl
theorem cc (p : β) (P : List β) (f : W β) :
    count (p::P) f = f p + count P f := rfl
theorem constant (P : List β) (a : Nat) : count P (fun _ => a) = P.length*a := by
  induction P with
  | nil => rw [cn,List.length_nil,Nat.zero_mul]
  | cons p P ih => rw [cc,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem cadd (P : List β) (f g : W β) :
    count P (fun p => f p + g p) = count P f + count P g := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [cc,cc,cc,ih]
    simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
theorem cmul (P : List β) (a : Nat) (f : W β) :
    count P (fun p => a * f p) = a * count P f := by
  induction P with
  | nil => rw [cn,cn,Nat.mul_zero]
  | cons p P ih => rw [cc,cc,ih,Nat.mul_add]
theorem same (P : List β) (f g : W β) (h : ∀ p, p ∈ P → f p = g p) :
    count P f = count P g := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [cc,cc,h p (by simp),ih (fun q hq => h q (by simp [hq]))]
theorem atMost (P : List β) (f : W β) (a : Nat) (h : ∀ p, p ∈ P → f p ≤ a) :
    count P f ≤ P.length*a ∧
      (count P f = P.length*a → ∀ p, p ∈ P → f p = a) := by
  induction P with
  | nil => simp [cn]
  | cons p P ih =>
    obtain ⟨h1,h2⟩ := ih (fun q hq => h q (by simp [hq]))
    have h3 := h p (by simp)
    rw [cc,List.length_cons,Nat.succ_mul]
    refine ⟨by omega,?_⟩
    intro he q hq
    rcases List.mem_cons.mp hq with e|e
    · subst q; omega
    · exact h2 (by omega) q e

theorem swapCounts (P : List β) (L : List α) (A : β → W α) :
    count P (fun p => count L (A p)) = count L (fun b => count P (fun p => A p b)) := by
  induction P with
  | nil => simp only [cn,constant,Nat.mul_zero]
  | cons p P ih =>
    simp only [cc,ih,cadd]

def distinct : List β → Prop
  | [] => True
  | p::P => p ∉ P ∧ distinct P

theorem peel {p : β} {P : List β} (hd : distinct P) (hp : p ∈ P) :
    ∃ R : List β, distinct R ∧ R.length + 1 = P.length ∧
      (∀ i, i ∈ R ↔ i ∈ P ∧ i ≠ p) ∧
      (∀ f, count P f = f p + count R f) := by
  induction P with
  | nil => simp at hp
  | cons a P ih =>
    rw [distinct] at hd
    rcases List.mem_cons.mp hp with h|h
    · subst a
      refine ⟨P,hd.2,rfl,?_,fun _ => rfl⟩
      intro i
      rw [List.mem_cons]
      constructor
      · intro hi
        exact ⟨.inr hi,fun e => hd.1 (e ▸ hi)⟩
      · rintro ⟨e|e,hn⟩
        · exact False.elim (hn e)
        · exact e
    obtain ⟨R,d,l,m,c⟩ := ih hd.2 h
    have ne : a ≠ p := fun he => hd.1 (he.symm ▸ h)
    refine ⟨a::R,⟨fun ha => hd.1 ((m a).mp ha).1,d⟩,by simp [l],?_,?_⟩
    · intro i
      rw [List.mem_cons,m,List.mem_cons]
      by_cases e : i=a
      · subst i; simp [ne]
      · simp [e]
    · intro f; rw [cc,c,cc,Nat.add_left_comm]

structure Packing (P : List β) (L : List α) (A : β → W α) : Prop where
  size : P.length = 30
  nodup : distinct P
  bit : ∀ p, p ∈ P → ∀ b, b ∈ L → A p b ≤ 1
  five : ∀ b, b ∈ L → count P (fun p => A p b) = 5
  pairs : ∀ p, p ∈ P → ∀ q, q ∈ P → q ≠ p → inner L (A p) (A q) ≤ 1

variable {P : List β} {L : List α} {A : β → W α}

theorem self (h : Packing P L A) {p : β} (hp : p ∈ P) :
    inner L (A p) (A p) = count L (A p) := by
  change count L (fun b => A p b * A p b) = _
  apply same
  intro b hb
  have e := h.bit p hp b hb
  have z : A p b = 0 ∨ A p b = 1 := by omega
  rcases z with e | e <;> rw [e] <;> rfl

theorem rowTotal (h : Packing P L A) (p : β) :
    count P (fun q => inner L (A p) (A q)) = 5 * count L (A p) := by
  change count P (fun q => count L (fun b => A p b * A q b)) = _
  rw [swapCounts P L (fun q b => A p b * A q b), ← cmul]
  apply same
  intro b hb
  rw [cmul,h.five b hb,Nat.mul_comm]

theorem other (h : Packing P L A) {p : β} (hp : p ∈ P) :
    ∃ R, distinct R ∧ R.length = 29 ∧ (∀ i, i ∈ R ↔ i ∈ P ∧ i ≠ p) ∧
      count R (fun q => inner L (A p) (A q)) = 4 * count L (A p) ∧
      ∀ q, q ∈ R → inner L (A p) (A q) ≤ 1 := by
  obtain ⟨R,d,l,m,c⟩ := peel h.nodup hp
  have e := rowTotal h p
  rw [c,self h hp] at e
  rw [h.size] at l
  exact ⟨R,d,by omega,m,by omega,fun q hq =>
    h.pairs p hp q ((m q).mp hq).1 ((m q).mp hq).2⟩

theorem sizeBound (h : Packing P L A) :
    L.length ≤ 42 ∧ (L.length = 42 → ∀ p, p ∈ P → count L (A p) = 7) := by
  have deg (p : β) (hp : p ∈ P) : count L (A p) ≤ 7 := by
    obtain ⟨R,_,l,_,c,m⟩ := other h hp
    have e := (atMost _ _ _ m).1
    rw [l,c] at e
    omega
  obtain ⟨u,v⟩ := atMost _ _ _ deg
  have t := swapCounts P L A
  rw [same L _ (fun _ => 5) h.five,constant] at t
  rw [h.size] at u v
  exact ⟨by omega,fun hl => v (by omega)⟩

def Perfect (P : List β) (F : β → β → Nat) :=
  ∀ p, p ∈ P → ∃ q, q ∈ P ∧ q ≠ p ∧ F p q = 0 ∧
    ∀ r, r ∈ P → r ≠ p → r ≠ q → F p r = 1

theorem matching (h : Packing P L A) (hl : L.length = 42) :
    Perfect P (fun p q => inner L (A p) (A q)) := by
  intro p hp
  obtain ⟨R,d,l,m,c,b⟩ := other h hp
  rw [(sizeBound h).2 hl p hp] at c
  have ex : ∃ q, q ∈ R ∧ inner L (A p) (A q) = 0 := by
    apply Classical.byContradiction
    intro hn
    have e (q : β) (hq : q ∈ R) : inner L (A p) (A q) = 1 := by
      have ne : inner L (A p) (A q) ≠ 0 := fun he => hn ⟨q,hq,he⟩
      have u := b q hq
      omega
    rw [same R _ _ e,constant,l] at c
    omega
  obtain ⟨q,hq,z⟩ := ex
  obtain ⟨T,_,lt,mt,ct⟩ := peel d hq
  rw [ct,z] at c
  have ones := (atMost T _ 1 (fun i hi => b i ((mt i).mp hi).1)).2 (by omega)
  obtain ⟨hq',ne⟩ := (m q).mp hq
  exact ⟨q,hq',ne,z,fun r hr u v => ones r ((mt r).mpr ⟨(m r).mpr ⟨hr,u⟩,v⟩)⟩

structure Paired (P : List β) (F : β → β → Nat) (x y : Fin n → β) : Prop where
  xm : ∀ i, x i ∈ P
  ym : ∀ i, y i ∈ P
  covers : ∀ p, p ∈ P → ∃ i, p = x i ∨ p = y i
  xx : ∀ i j, i ≠ j → F (x i) (x j) = 1
  yy : ∀ i j, i ≠ j → F (y i) (y j) = 1
  xy : ∀ i j, F (x i) (y j) = if i=j then 0 else 1

theorem extendSide {F : β → β → Nat} (s : ∀ i j, F i j = F j i)
    (p : β) (x : Fin n → β)
    (h : ∀ i j, i ≠ j → F (x i) (x j) = 1) (e : ∀ i, F p (x i) = 1) :
    ∀ i j, i ≠ j → F (head p x i) (head p x j) = 1 := by
  rw [Fin.forall_fin_succ]
  constructor
  · rw [Fin.forall_fin_succ]
    exact ⟨fun hn => False.elim (hn rfl),fun i _ => e i⟩
  · intro i
    rw [Fin.forall_fin_succ]
    exact ⟨fun _ => (s _ _).trans (e i),
      fun j hn => h i j (fun he => hn (congrArg Fin.succ he))⟩

theorem pairing {F : β → β → Nat} (s : ∀ i j, F i j = F j i)
    (d : distinct P) (h : Perfect P F) (len : P.length = 2*n) :
    ∃ x y : Fin n → β, Paired P F x y := by
  induction n generalizing P with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,?_,
      fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
    intro p hp
    obtain ⟨_,_,l,_⟩ := peel d hp
    omega
  | succ n ih =>
    have ex : ∃ p, p ∈ P := by
      cases P with
      | nil => simp at len; omega
      | cons p P => exact ⟨p,by simp⟩
    obtain ⟨p,hp⟩ := ex
    obtain ⟨q,hq,ne,z,e⟩ := h p hp
    obtain ⟨a,ha,na,za,ea⟩ := h q hq
    have eq : p = a := by
      apply Classical.byContradiction
      intro hn
      have bad := ea p hp (Ne.symm ne) hn
      rw [s,z] at bad
      contradiction
    subst a
    obtain ⟨R,dR,lR,mR,_⟩ := peel d hp
    obtain ⟨T,dT,lT,mT,_⟩ := peel dR ((mR q).mpr ⟨hq,ne⟩)
    have mem (r : β) : r ∈ T ↔ (r ∈ P ∧ r ≠ p) ∧ r ≠ q := by rw [mT,mR]
    have sub (r : β) (hr : r ∈ T) : r ∈ P := ((mem r).mp hr).1.1
    have ep (r : β) (hr : r ∈ T) : F p r = 1 :=
      e r (sub r hr) ((mem r).mp hr).1.2 ((mem r).mp hr).2
    have eq' (r : β) (hr : r ∈ T) : F q r = 1 :=
      ea r (sub r hr) ((mem r).mp hr).2 ((mem r).mp hr).1.2
    have ht : Perfect T F := by
      intro r hr
      obtain ⟨u,hu,nu,zu,eu⟩ := h r (sub r hr)
      rw [s] at zu
      have np : u ≠ p := by
        intro he; subst u; rw [ep r hr] at zu; contradiction
      have nq : u ≠ q := by
        intro he; subst u; rw [eq' r hr] at zu; contradiction
      exact ⟨u,(mem u).mpr ⟨⟨hu,np⟩,nq⟩,nu,(s _ _).trans zu,fun v hv => eu v (sub v hv)⟩
    obtain ⟨x,y,t⟩ := ih dT ht (by omega)
    refine ⟨head p x,head q y,Fin.forall_fin_succ.mpr ⟨hp,fun i => sub _ (t.xm i)⟩,
      Fin.forall_fin_succ.mpr ⟨hq,fun i => sub _ (t.ym i)⟩,?_,
      extendSide s p x t.xx (fun i => ep _ (t.xm i)),
      extendSide s q y t.yy (fun i => eq' _ (t.ym i)),?_⟩
    · intro r hr
      by_cases np : r=p
      · exact ⟨0,.inl np⟩
      by_cases nq : r=q
      · exact ⟨0,.inr nq⟩
      obtain ⟨i,hi⟩ := t.covers r ((mem r).mpr ⟨⟨hr,np⟩,nq⟩)
      exact ⟨i.succ,hi⟩
    · rw [Fin.forall_fin_succ]
      constructor
      · rw [Fin.forall_fin_succ]
        constructor
        · rw [if_pos rfl]; exact z
        · intro j; rw [if_neg (Ne.symm (Fin.succ_ne_zero j))]; exact ep _ (t.ym j)
      · intro i
        rw [Fin.forall_fin_succ]
        constructor
        · rw [if_neg (Fin.succ_ne_zero i),s]; exact eq' _ (t.xm i)
        · intro j; simp only [Fin.succ_inj]; exact t.xy i j

theorem innerOnes (L : List α) (x : W α) :
    inner L x (fun _ => 1) = count L x := by
  change count L (fun b => x b * 1) = _
  simp only [Nat.mul_one]

theorem incidenceCounts (h : Packing P L A) (hl : L.length = 42)
    {x y : G → β} (t : Paired P (fun p q => inner L (A p) (A q)) x y) :
    Counts L (fun i => A (x i)) (fun i => A (y i)) := by
  have deg := (sizeBound h).2 hl
  constructor
  · exact hl
  · intro i j
    by_cases e : i=j
    · subst j; rw [if_pos rfl,self h (t.xm i),deg _ (t.xm i)]
    · rw [if_neg e]; exact t.xx i j e
  · intro i j
    by_cases e : i=j
    · subst j; rw [if_pos rfl,self h (t.ym i),deg _ (t.ym i)]
    · rw [if_neg e]; exact t.yy i j e
  · exact t.xy
  · intro i; rw [innerOnes,deg _ (t.xm i)]
  · intro i; rw [innerOnes,deg _ (t.ym i)]

/-- From a 30-point packing of 42 five-sets, recover mate pairs
    and group colors with both moment congruences and all block sums. -/
theorem packingColors (h : Packing P L A) (hl : L.length = 42) :
    ∃ (x y : G → β) (c : V G),
      Paired P (fun p q => inner L (A p) (A q)) x y ∧
      (∃ i j, c i ≠ c j) ∧ weight c % 5 = 0 ∧ square c % 5 = 0 ∧
      ∀ b, b ∈ L →
        combine (fun i k => A (x i) k + A (y i) k) c b % 5 = 0 := by
  obtain ⟨x,y,t⟩ := pairing (n:=15) (fun i j => flip L (A i) (A j)) h.nodup
    (matching h hl) h.size
  obtain ⟨c,hc⟩ := coloring (incidenceCounts h hl t)
  exact ⟨x,y,c,t,hc⟩

/- Shape equations for the exhaustive enumeration. -/

def rowSum (I : List G) (S : G → W α) : W α :=
  fun b => count I (fun i => S i b)
theorem collect (I : List G) (S : G → W α) (z : W α) :
    inner L (rowSum I S) z = count I (fun i => inner L (S i) z) := by
  induction I with
  | nil => exact emptyInner _ _
  | cons p I ih =>
    change inner L (fun b => S p b + rowSum I S b) z = _
    rw [iadd,ih,cc]

theorem exceptional (I : List G) (d : distinct I) (f : W G) (g : G) (a t : Nat)
    (h : ∀ i, f i = if i=g then a+t else a) :
    count I f = I.length*a + if g ∈ I then t else 0 := by
  by_cases m : g ∈ I
  · obtain ⟨R,_,hr,mr,cr⟩ := peel d m
    rw [if_pos m,cr,h,if_pos rfl,← hr,Nat.succ_mul]
    have e (i : G) (hi : i ∈ R) : f i = a := by rw [h,if_neg ((mr i).mp hi).2]
    rw [same R _ _ e,constant]
    omega
  · rw [if_neg m,Nat.add_zero,← constant]
    apply same
    intro i hi
    rw [h,if_neg (show i ≠ g from fun e => m (e ▸ hi))]

variable {X Y : G → W α}
def shape (X Y : G → W α) (I : List G) := rowSum I (groupRow X Y)

theorem once {I : List G} (h : Counts L X Y) (d : distinct I) (g : G) :
    inner L (shape X Y I) (groupRow X Y g) = I.length*4 + if g ∈ I then 10 else 0 := by
  rw [shape,collect]
  exact exceptional _ d _ g 4 10 (fun i => grouped h i g)

theorem localRows {I : List G} (h : Counts L X Y) (d : distinct I) (g : G) :
    inner L (shape X Y I) (X g) = I.length*2 + (if g ∈ I then 5 else 0) ∧
    inner L (shape X Y I) (Y g) = I.length*2 + (if g ∈ I then 5 else 0) := by
  rw [shape,collect,collect]
  constructor
  · apply exceptional _ d _ g 2 5
    intro i
    unfold groupRow
    rw [iadd,h.xx,flip L (Y i),h.xy]
    by_cases e : i=g
    · simp only [if_pos e,if_pos e.symm]
    · simp only [if_neg e,if_neg (Ne.symm e)]
  · apply exceptional _ d _ g 2 5
    intro i
    unfold groupRow
    rw [iadd,h.xy,h.yy]
    split <;> rfl

def ClassOf (c : V G) (a : K) (I : List G) :=
  distinct I ∧ ∀ i, i ∈ I ↔ c i = a

theorem shapeTotal (h : Counts L X Y) (I : List G) :
    count L (shape X Y I) = I.length * 14 := by
  rw [← innerOnes,shape,collect,← constant]
  apply same
  intro i _
  unfold groupRow
  rw [iadd,h.xu,h.yu]

theorem pairTotal {c : V G} {i j : K} {I J : List G} (h : Counts L X Y)
    (hi : ClassOf c i I) (hj : ClassOf c j J) :
    inner L (shape X Y I) (shape X Y J) =
      I.length*(J.length*4 + if i=j then 10 else 0) := by
  rw [show shape X Y I = rowSum I (groupRow X Y) from rfl,collect,← constant]
  apply same
  intro g hg
  rw [flip,once h hj.1]
  have e : g ∈ J ↔ i=j := by rw [hj.2,(hi.2 g).mp hg]
  by_cases a : i=j
  · rw [if_pos (e.mpr a),if_pos a]
  · rw [if_neg (fun b => a (e.mp b)),if_neg a]

theorem zeroInner (x y : W α) (h : inner L x y = 0) (b : α) (hb : b ∈ L) :
    x b * y b = 0 := by
  induction L with
  | nil => simp at hb
  | cons p L ih =>
    rw [inn] at h
    rcases List.mem_cons.mp hb with e|e
    · subst b; exact Nat.eq_zero_of_add_eq_zero_right h
    · exact ih (Nat.eq_zero_of_add_eq_zero_left h) e

theorem shapeBound (h : Packing P L A) (hl : L.length = 42)
    {x y : G → β} (t : Paired P (fun p q => inner L (A p) (A q)) x y)
    (I : List G) (b : α) (hb : b ∈ L) :
    shape (fun i => A (x i)) (fun i => A (y i)) I b ≤ I.length := by
  have u (i : G) (_ : i ∈ I) : A (x i) b + A (y i) b ≤ 1 := by
    have e := (incidenceCounts h hl t).xy i i
    rw [if_pos rfl] at e
    have z := zeroInner _ _ e b hb
    have v := h.bit _ (t.xm i) b hb
    have w := h.bit _ (t.ym i) b hb
    rcases Nat.mul_eq_zero.mp z with z|z <;> omega
  exact Nat.le_trans (atMost _ _ 1 u).1 (by rw [Nat.mul_one]; exact Nat.le_refl _)


theorem classes (c : V G) (i : K) : ∃ I, ClassOf c i I := by
  let all : List G := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  have mem : ∀ j, j ∈ all := by dsimp only [all]; decide
  have hd : distinct all := by
    dsimp only [all]
    simp only [distinct]
    decide
  have keep (S : List G) (hs : distinct S) : distinct (S.filter fun g => c g == i) := by
    induction S with
    | nil => exact True.intro
    | cons g S ih =>
      rw [distinct] at hs
      rw [List.filter_cons]
      split
      · exact ⟨fun h => hs.1 (List.mem_filter.mp h).1,ih hs.2⟩
      · exact ih hs.2
  refine ⟨_,keep all hd,?_⟩
  intro j
  simp [List.mem_filter,mem j]

theorem falling (L : List α) (x : W α) :
    count L (fun b => x b * (x b - 1)) + count L x = inner L x x := by
  rw [← cadd]
  change _ = count L (fun b => x b * x b)
  apply same
  intro b _
  cases x b with
  | zero => rfl
  | succ a => rw [Nat.succ_sub_one,Nat.mul_succ _ a]


/-- Exact ordered-pair equation on one list of groups per color. -/
theorem ordered {c : V G} {I : K → List G} (h : Counts L X Y)
    (hc : ∀ i, ClassOf c i (I i)) (i j : K) :
    count L (fun b => shape X Y (I i) b * (shape X Y (I j) b - if i=j then 1 else 0)) =
      4 * (I i).length * ((I j).length - if i=j then 1 else 0) := by
  by_cases e : i=j
  · subst j
    simp only [if_pos rfl,if_true]
    have eq := falling L (shape X Y (I i))
    rw [shapeTotal h,pairTotal h (hc i) (hc i),if_pos rfl] at eq
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    rw [Nat.mul_add] at eq
    have k (n : Nat) : n*(n*4) = 4*n*n := by
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    rw [k] at eq
    omega
  · simp only [if_neg e,Nat.sub_zero]
    change inner L (shape X Y (I i)) (shape X Y (I j)) = _
    rw [pairTotal h (hc i) (hc j),if_neg e,Nat.add_zero]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

#print axioms classes
#print axioms ordered
#print axioms sizeBound
#print axioms packingColors
#print axioms shapeTotal
#print axioms localRows
#print axioms pairTotal
#print axioms shapeBound
end Coloring
