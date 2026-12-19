import Color

/- Certifying the profile reduction for A(30,8,5), Lean 4.9.0. -/
namespace Profiles
open Coloring
set_option autoImplicit false
variable {α : Type}

structure Five where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def colors : List K := [0,1,2,3,4]
theorem member : ∀ i : K, i ∈ colors := by decide

def Five.atK (v : Five) (i : K) : Nat :=
  match i.val with
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | 3 => v.d
  | _ => v.e

def pack (f : K → Nat) : Five := ⟨f 0,f 1,f 2,f 3,f 4⟩
@[simp] theorem getPack (f : K → Nat) (i : K) : (pack f).atK i = f i := by
  revert i
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun i => Fin.elim0 i⟩
@[simp] theorem packGet (v : Five) : pack v.atK = v := rfl

def Five.total (v : Five) := v.a + v.b + v.c + v.d + v.e
def Five.first (v : Five) := v.b + 2*v.c + 3*v.d + 4*v.e
def Five.second (v : Five) := v.b + 4*v.c + 9*v.d + 16*v.e

def upto : Nat → List Nat
  | 0 => [0]
  | m+1 => (m+1) :: upto m
theorem inUpto {x m : Nat} (h : x ≤ m) : x ∈ upto m := by
  induction m with
  | zero => simp [upto, show x = 0 by omega]
  | succ m ih =>
    rw [upto, List.mem_cons]
    by_cases hn : x = m+1
    · exact .inl hn
    · exact .inr (ih (by omega))

def tuples (k : Nat) : List Five :=
  (upto k).bind fun a =>
  (upto (k-a)).bind fun b =>
  (upto (k-a-b)).bind fun c =>
  (upto (k-a-b-c)).map fun d => ⟨a,b,c,d,k-a-b-c-d⟩

theorem tupleMem (v : Five) (k : Nat) (h : v.total = k) : v ∈ tuples k := by
  obtain ⟨a,b,c,d,e⟩ := v
  simp only [Five.total] at h
  simp only [tuples,List.mem_bind,List.mem_map]
  exact ⟨a,inUpto (by omega),b,inUpto (by omega),c,inUpto (by omega),d,inUpto (by omega),by simp; omega⟩

def baseN := (tuples 15).filter fun n =>
  n.first % 5 == 0 && n.second % 5 == 0 && colors.all (fun i => n.atK i < 15)
def baseS := (tuples 5).filter fun v => v.first % 5 == 0
def allowed (n : Five) := baseS.filter fun v => colors.all (fun i => v.atK i ≤ n.atK i)
def pair (i j : K) (v : Five) := v.atK i * (v.atK j - if i=j then 1 else 0)

structure Instance (L : List α) (n : Five) (S : α → Five) : Prop where
  incl : ∀ b, b ∈ L → S b ∈ allowed n
  eqs : ∀ i j, count L (fun b => pair i j (S b)) = 4 * pair i j n

-- A relabeling maps new indices to old ones.
abbrev Relabel := K → K
def Five.act (v : Five) (f : Relabel) := pack (fun i => v.atK (f i))
def Perm (f : Relabel) := (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j)
def good (f : Relabel) : Bool := decide ((∀ i j, f i = f j → i = j) ∧ (∀ j, ¬ ∀ i, f i ≠ j)) &&
  baseS.all (fun v => decide (v.act f ∈ baseS))

def maps : List Relabel :=
  ([1,2,3,4] : List K).bind fun a => colors.map fun b i => a*i+b

theorem splitB {a b : Bool} (h : a && b) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem reindex {L : List α} {n : Five} {S : α → Five} (h : Instance L n S)
    {f : Relabel} (hf : good f) : Instance L (n.act f) (fun b => (S b).act f) := by
  constructor
  · intro b hb
    obtain ⟨hs,le⟩ := List.mem_filter.mp (h.incl b hb)
    refine List.mem_filter.mpr ⟨of_decide_eq_true (List.all_eq_true.mp (splitB hf).2 _ hs),?_⟩
    apply List.all_eq_true.mpr
    intro i _
    simp only [Five.act,getPack]
    exact List.all_eq_true.mp le _ (member (f i))
  · intro i j
    have inj : ∀ i j, f i = f j → i = j := by
      have hg : (∀ i j, f i = f j → i = j) ∧ (∀ j, ¬ ∀ i, f i ≠ j) :=
        of_decide_eq_true (splitB hf).1
      exact hg.1
    have e : (f i = f j) ↔ i=j := ⟨inj i j,congrArg f⟩
    simpa only [pair,Five.act,getPack,e] using h.eqs (f i) (f j)
def hit (s v : Five) : Nat := if v=s then 1 else 0
def freq (L : List α) (S : α → Five) (s : Five) :=
  count L (fun b => hit s (S b))

-- Bound a free multiplicity by any pair equation with positive coefficient.
structure FreeVar where
  s : Five
  i : K
  j : K

def FreeVar.cap (v : FreeVar) (n : Five) :=
  4 * pair v.i v.j n / pair v.i v.j v.s

theorem within {L : List α} {n : Five} {S : α → Five} (h : Instance L n S)
    (v : FreeVar) (hp : 0 < pair v.i v.j v.s) :
    freq L S v.s ≤ v.cap n := by
  apply (Nat.le_div_iff_mul_le hp).mpr
  rw [Nat.mul_comm, freq, ← cmul, ← h.eqs]
  clear h
  induction L with
  | nil => exact Nat.le_refl 0
  | cons b L ih =>
    rw [cc,cc]
    apply Nat.add_le_add _ ih
    by_cases eq : S b = v.s <;> simp [hit,eq]

abbrev Assign := Five → Nat
def trials (n : Five) : List FreeVar → List Assign
  | [] => [fun _ => 0]
  | v::vs => (trials n vs).bind fun u =>
    (upto (v.cap n)).map fun x s => if s=v.s then x else u s

theorem trialMem {L : List α} {n : Five} {S : α → Five} (h : Instance L n S)
    (vs : List FreeVar) (hp : ∀ v, v ∈ vs → 0 < pair v.i v.j v.s) :
    ∃ u, u ∈ trials n vs ∧ ∀ v, v ∈ vs → u v.s = freq L S v.s := by
  induction vs with
  | nil => exact ⟨_,List.mem_cons_self ..,by simp⟩
  | cons v vs ih =>
    obtain ⟨u,hu,e⟩ := ih (fun w hw => hp w (by simp [hw]))
    refine ⟨fun s => if s=v.s then freq L S v.s else u s,?_,?_⟩
    · rw [trials,List.mem_bind]
      exact ⟨u,hu,List.mem_map.mpr ⟨_,inUpto (within h v (hp v (by simp))),rfl⟩⟩
    · intro w hw
      dsimp only
      split
      next h' => rw [h']
      next h' =>
        rcases List.mem_cons.mp hw with he|he
        · exact False.elim (h' (he ▸ rfl))
        · exact e w he

-- Each term uses either a known ordered pair total or a free count.
inductive Query where
  | p (i j : K)
  | f (s : Five)
def Query.ok (vs : List FreeVar) : Query → Bool
  | .p _ _ => true
  | .f s => vs.any (fun v => decide (v.s = s))
def Query.col (s : Five) : Query → Nat
  | .p i j => pair i j s
  | .f a => hit a s
def Query.rhs (n : Five) (u : Assign) : Query → Nat
  | .p i j => 4 * pair i j n
  | .f a => u a
abbrev Form := List (Nat × Query)
def evalF (a : Form) (g : Query → Nat) := count a (fun t => t.1 * g t.2)

theorem linForm {L : List α} {n : Five} {S : α → Five} (h : Instance L n S)
    {vs : List FreeVar} {u : Assign} (e : ∀ v, v ∈ vs → u v.s = freq L S v.s)
    (a : Form) (ha : a.all (fun t => t.2.ok vs)) :
    evalF a (Query.rhs n u) = count L (fun b => evalF a (Query.col (S b))) := by
  unfold evalF
  rw [swapCounts L]
  apply same
  intro t ht
  rw [cmul]
  have hok := List.all_eq_true.mp ha _ ht
  congr 1
  cases ht2 : t.2 with
  | p i j => exact (h.eqs i j).symm
  | f s =>
    rw [ht2,Query.ok] at hok
    obtain ⟨v,hv,he⟩ := List.any_eq_true.mp hok
    rw [← of_decide_eq_true he]
    exact e v hv
-- A row certificate isolates d times the multiplicity of s. Coefficients
-- of opposite signs are placed on opposite sides to use Nat arithmetic.
structure Row where
  s : Five
  d : Nat
  pos : Form
  neg : Form

def Row.valid (n : Five) (vs : List FreeVar) (r : Row) :=
  decide (0 < r.d) && r.pos.all (fun t => t.2.ok vs) &&
  r.neg.all (fun t => t.2.ok vs) &&
  (allowed n).all (fun v => decide (evalF r.pos (Query.col v) =
    r.d * hit r.s v + evalF r.neg (Query.col v)))

def Row.value (n : Five) (u : Assign) (r : Row) :=
  (evalF r.pos (Query.rhs n u) - evalF r.neg (Query.rhs n u)) / r.d
def Row.exactAt (n : Five) (u : Assign) (r : Row) :=
  decide (evalF r.pos (Query.rhs n u) =
    r.d * r.value n u + evalF r.neg (Query.rhs n u))

theorem isolate {L : List α} {n : Five} {S : α → Five} (h : Instance L n S)
    {vs : List FreeVar} {u : Assign} (e : ∀ v, v ∈ vs → u v.s = freq L S v.s)
    (r : Row) (ok : r.valid n vs) :
    r.value n u = freq L S r.s ∧ r.exactAt n u = true := by
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hd,hp⟩,hn⟩,hc⟩ := ok
  have eq : evalF r.pos (Query.rhs n u) =
      r.d * freq L S r.s + evalF r.neg (Query.rhs n u) := by
    rw [linForm h e _ hp,linForm h e _ hn,freq,← cmul,← cadd]
    apply same
    intro b hb
    exact of_decide_eq_true (List.all_eq_true.mp hc _ (h.incl b hb))
  have hv : r.value n u = freq L S r.s := by
    rw [Row.value,eq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hd]
  exact ⟨hv,decide_eq_true (by rw [hv,eq])⟩


structure Table where
  n : Five
  rows : List (Five × Nat)
def Table.mult (p : Table) (s : Five) :=
  count p.rows (fun t => t.2 * hit s t.1)

structure Plan where
  n : Five
  vars : List FreeVar
  rows : List Row

def Plan.valid (q : Plan) :=
  q.vars.all (fun v => decide (0 < pair v.i v.j v.s)) &&
  q.rows.all (Row.valid q.n q.vars) &&
  (allowed q.n).all (fun v => q.rows.any (fun r => decide (r.s = v)))

def fits (n : Five) (z : List (Five × Nat)) (p : Table) (f : Relabel) :=
  decide (n.act f = p.n) &&
  z.all (fun t => decide (p.mult (t.1.act f) = t.2)) &&
  p.rows.all (fun t => z.any (fun w => decide (w.1.act f = t.1)))

def Plan.check (q : Plan) (ps : List Table) : Bool :=
  q.valid && (trials q.n q.vars).all fun u =>
    !(q.rows.all (Row.exactAt q.n u)) ||
    (let z := q.rows.map fun r => (r.s,r.value q.n u)
     ps.any fun p => maps.any fun f => fits q.n z p f)

def complete (qs : List Plan) (ps : List Table) :=
  maps.all good &&
  baseN.all (fun n => maps.any (fun f => qs.any (fun q => decide (n.act f = q.n)))) &&
  qs.all (fun q => q.check ps)

theorem actInj {f : Relabel} (hf : Perm f) {x y : Five} (h : x.act f = y.act f) :
    x = y := by
  have surj := hf.2
  have eq : x.atK = y.atK := by
    funext j
    obtain ⟨i,rfl⟩ := surj j
    simpa only [Five.act,getPack] using congrArg (fun v : Five => v.atK i) h
  exact congrArg pack eq

theorem permOf {f : Relabel} (h : good f) : Perm f := by
  have hg : (∀ i j, f i = f j → i = j) ∧ (∀ j, ¬ ∀ i, f i ≠ j) :=
    of_decide_eq_true (splitB h).1
  refine ⟨hg.1,fun j => Classical.byContradiction fun hn => hg.2 j ?_⟩
  exact fun i e => hn ⟨i,e⟩

theorem allZero (L : List α) (f : α → Nat) (h : ∀ i, i ∈ L → f i = 0) :
    count L f = 0 :=
  (same L f (fun _ => 0) h).trans (by rw [constant,Nat.mul_zero])

theorem represents {L : List α} {q : Plan} {S : α → Five} (h : Instance L q.n S)
    {ps : List Table} (hm : maps.all good) (hc : q.check ps) :
    ∃ p, p ∈ ps ∧ ∃ f, Perm f ∧ q.n.act f = p.n ∧
      ∀ s, freq L (fun b => (S b).act f) s = p.mult s := by
  obtain ⟨hv,ht⟩ := splitB hc
  obtain ⟨hv,hs⟩ := splitB hv
  obtain ⟨hp,hr⟩ := splitB hv
  obtain ⟨u,hu,e⟩ := trialMem h q.vars (fun v hv =>
    of_decide_eq_true (List.all_eq_true.mp hp _ hv))
  have ex : q.rows.all (Row.exactAt q.n u) := List.all_eq_true.mpr fun r hmem =>
    (isolate h e r (List.all_eq_true.mp hr _ hmem)).2
  have t := List.all_eq_true.mp ht _ hu
  simp only [ex,Bool.not_true,Bool.false_or] at t
  obtain ⟨p,hp',hf⟩ := List.any_eq_true.mp t
  obtain ⟨f,hf',fit⟩ := List.any_eq_true.mp hf
  have perm := permOf (List.all_eq_true.mp hm _ hf')
  obtain ⟨left,right⟩ := splitB fit
  obtain ⟨hn,he⟩ := splitB left
  refine ⟨p,hp',f,perm,of_decide_eq_true hn,?_⟩
  intro s
  by_cases m : ∃ r, r ∈ q.rows ∧ r.s.act f = s
  · obtain ⟨r,hr',rfl⟩ := m
    have hh := of_decide_eq_true (List.all_eq_true.mp he
      (r.s,r.value q.n u) (List.mem_map.mpr ⟨r,hr',rfl⟩))
    rw [hh,(isolate h e r (List.all_eq_true.mp hr _ hr')).1]
    apply same
    intro b _
    have iff : (S b).act f = r.s.act f ↔ S b = r.s := ⟨actInj perm,fun e' => e' ▸ rfl⟩
    simp only [hit,iff]
  · have ha : freq L (fun b => (S b).act f) s = 0 := by
      apply allZero
      intro b hb
      obtain ⟨r,hr',he'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs _ (h.incl b hb))
      have ne : (S b).act f ≠ s := fun e' => m ⟨r,hr',by rw [of_decide_eq_true he',e']⟩
      simp [hit,ne]
    rw [ha]
    apply Eq.symm
    apply allZero
    intro w hw
    obtain ⟨z,hz,hz'⟩ := List.any_eq_true.mp (List.all_eq_true.mp right _ hw)
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hz
    have ne : w.1 ≠ s := fun e' => m ⟨r,hr',(of_decide_eq_true hz').trans e'⟩
    simp [hit,ne]

theorem classify {L : List α} {n : Five} {S : α → Five} (h : Instance L n S)
    (hn : n ∈ baseN) {qs : List Plan} {ps : List Table} (hc : complete qs ps) :
    ∃ p, p ∈ ps ∧ ∃ f, Perm f ∧ n.act f = p.n ∧
      ∀ s, freq L (fun b => (S b).act f) s = p.mult s := by
  obtain ⟨ha,hq⟩ := splitB hc
  obtain ⟨hm,he⟩ := splitB ha
  obtain ⟨g,hg,hg'⟩ := List.any_eq_true.mp (List.all_eq_true.mp he _ hn)
  obtain ⟨q,hq',hn'⟩ := List.any_eq_true.mp hg'
  have goodg := List.all_eq_true.mp hm _ hg
  have h' := reindex h goodg
  rw [of_decide_eq_true hn'] at h'
  obtain ⟨p,hp,f,hf,hp',hv⟩ := represents h' hm (List.all_eq_true.mp hq _ hq')
  refine ⟨p,hp,fun i => g (f i),?_,?_,?_⟩
  · refine ⟨fun i j e => hf.1 i j ((permOf goodg).1 _ _ e),?_⟩
    intro j
    obtain ⟨i,rfl⟩ := (permOf goodg).2 j
    obtain ⟨k,rfl⟩ := hf.2 i
    exact ⟨k,rfl⟩
  · rw [← hp',← of_decide_eq_true hn']
    simp only [Five.act,getPack]
  · simpa only [Five.act,getPack] using hv

end Profiles
