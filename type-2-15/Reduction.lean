import Cases

/- Connect the profile certificate to an arbitrary packing at equality. -/
namespace Profiles
open Coloring
set_option autoImplicit false
variable {α β : Type}

def groups : List G := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
theorem allGroups : ∀ g : G, g ∈ groups := by decide
theorem distinctG : distinct groups := by simp only [groups,distinct]; decide
theorem distinctK : distinct colors := by simp only [colors,distinct]; decide

-- Sum over a subset by extending the summand by zero.
theorem subsetSum {L I : List G} (d : distinct L) (e : distinct I)
    (sub : ∀ g, g ∈ I → g ∈ L) (f u : G → Nat)
    (eq : ∀ g, g ∈ L → u g = if g ∈ I then f g else 0) :
    count L u = count I f := by
  induction I generalizing L with
  | nil =>
    rw [cn]
    exact allZero L _ (fun i hi => by simpa using eq i hi)
  | cons g I ih =>
    obtain ⟨R,dr,_,mr,cr⟩ := peel d (sub g (by simp))
    rw [cr,eq g (sub g (by simp)),if_pos (by simp),cc]
    rw [distinct] at e
    have ne (x : G) (hx : x ∈ I) : x ≠ g := fun h => e.1 (h ▸ hx)
    refine congrArg (f g + ·) (ih dr e.2 (fun x hx =>
      (mr x).mpr ⟨sub x (by simp [hx]),ne x hx⟩) ?_)
    intro x hx
    obtain ⟨hl,hn⟩ := (mr x).mp hx
    simp [eq x hl,hn]

variable {c : V G} {I : K → List G}
theorem regroup (hc : ∀ i, ClassOf c i (I i)) (f : K → Nat) (w : G → Nat) :
    count colors (fun i => f i * count (I i) w) =
    count groups (fun g => f (c g) * w g) := by
  let u := fun (i : K) (g : G) => if c g = i then f i * w g else 0
  have eq (i : K) : f i * count (I i) w = count groups (u i) := by
    rw [← cmul]
    apply Eq.symm
    apply subsetSum distinctG (hc i).1 (fun g _ => allGroups g)
    intro g _
    simp only [u,(hc i).2]
  simp only [eq]
  rw [swapCounts]
  apply same
  intro g _
  obtain ⟨R,_,_,mr,cr⟩ := peel distinctK (member (c g))
  rw [cr,allZero R _ (by
    intro i hi
    simp only [u,if_neg (Ne.symm ((mr i).mp hi).2)])]
  simp [u]

def sizes (I : K → List G) := pack fun i => (I i).length
def blocks (I : K → List G) (X Y : G → W α) (b : α) :=
  pack fun i => shape X Y (I i) b

theorem totals (w : K → Nat) :
    (pack w).total = count colors (fun i => 1 * w i) := by
  simp only [Five.total,pack,colors,cc,cn,Nat.one_mul,Nat.add_zero,Nat.add_assoc]

theorem firstMoment (w : K → Nat) :
    (pack w).first = count colors (fun i => i.val * w i) := by
  simp only [Five.first,pack,colors,cc,cn]
  change _ = 0*w 0+(1*w 1+(2*w 2+(3*w 3+(4*w 4+0))))
  omega

theorem secondMoment (w : K → Nat) :
    (pack w).second = count colors (fun i => (i.val*i.val) * w i) := by
  simp only [Five.second,pack,colors,cc,cn]
  change _ = 0*w 0+(1*w 1+(4*w 2+(9*w 3+(16*w 4+0))))
  omega

theorem histogram (hc : ∀ i, ClassOf c i (I i)) (hn : ∃ i j, c i ≠ c j)
    (hw : weight c % 5 = 0) (hq : square c % 5 = 0) : sizes I ∈ baseN := by
  have eq (f : K → Nat) : count colors (fun i => f i * (I i).length) =
      count groups (fun g => f (c g) * 1) := by
    simpa only [constant,Nat.mul_one] using (regroup hc f (fun _ => 1))
  apply List.mem_filter.mpr
  constructor
  · apply tupleMem
    rw [sizes,totals,eq,constant]
    rfl
  · simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [sizes,firstMoment,eq]
      exact hw
    · rw [sizes,secondMoment,eq]
      simp only [Nat.mul_one]
      exact hq
    · intro i _
      rw [sizes,getPack]
      let u := fun g => if c g = i then 1 else 0
      have h : count groups u = (I i).length := by
        have t := subsetSum distinctG (hc i).1 (fun g _ => allGroups g) (fun _ => 1) u
          (by intro g _; simp only [u,(hc i).2])
        simpa only [constant,Nat.mul_one] using t
      obtain ⟨le,full⟩ := atMost groups u 1 (by intro g _; dsimp only [u]; split <;> decide)
      rw [h,show groups.length = 15 from rfl] at le full
      apply Nat.lt_of_le_of_ne (by omega)
      intro he
      have sameC (g : G) : c g = i := by
        have t := full he g (allGroups g)
        by_cases z : c g = i
        · exact z
        · simp [u,z] at t
      obtain ⟨x,y,hxy⟩ := hn
      exact hxy ((sameC x).trans (sameC y).symm)
theorem rigid (x : Nat) : 10*x ≤ x*x+25 ∧ (10*x = x*x+25 → x = 5) := by
  by_cases h : 5 ≤ x
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : k ≤ k*k := by
      cases k with
      | zero => decide
      | succ k => rw [Nat.mul_succ]; exact Nat.le_add_left _ _
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  · have e : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> decide

theorem variance (L : List α) (x : W α) :
    10*count L x ≤ inner L x x + 25*L.length ∧
    (10*count L x = inner L x x + 25*L.length → ∀ b, b ∈ L → x b = 5) := by
  induction L with
  | nil => simp [cn,inner]
  | cons b L ih =>
    rw [cc,inn,List.length_cons]
    have t := rigid (x b)
    constructor
    · omega
    · intro eq a ha
      rcases List.mem_cons.mp ha with rfl|hm
      · omega
      · exact ih.2 (by omega) a hm

variable {P : List β} {L : List α} {A : β → W α}
theorem fiveRows {X Y : G → W α} (h : Counts L X Y) :
    ∀ b, b ∈ L → shape X Y groups b = 5 := by
  apply (variance L _).2
  rw [shapeTotal h]
  have eq : inner L (shape X Y groups) (shape X Y groups) = 15 * 70 := by
    change inner L (rowSum groups (groupRow X Y)) (shape X Y groups) = _
    rw [collect,← show groups.length = 15 from rfl,← constant]
    apply same
    intro g hg
    rw [Coloring.flip,once h distinctG,if_pos hg]
    rfl
  rw [eq,h.len]
  rfl

theorem toInstance (h : Packing P L A) (hl : L.length = 42)
    {x y : G → β} (t : Paired P (fun p q => inner L (A p) (A q)) x y)
    (hc : ∀ i, ClassOf c i (I i))
    (hz : ∀ b, b ∈ L → combine (fun i k => A (x i) k + A (y i) k) c b % 5 = 0) :
    Instance L (sizes I) (blocks I (fun i => A (x i)) (fun i => A (y i))) := by
  have ht := incidenceCounts h hl t
  constructor
  · intro b hb
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_filter.mpr
      constructor
      · apply tupleMem
        simp only [blocks,totals,shape,rowSum,regroup hc]
        simp only [Nat.one_mul]
        exact fiveRows ht b hb
      · simp only [blocks,firstMoment,shape,rowSum,regroup hc,beq_iff_eq]
        exact hz b hb
    · apply List.all_eq_true.mpr
      intro i _
      rw [blocks,sizes,getPack,getPack,decide_eq_true_eq]
      exact shapeBound h hl t _ _ hb
  · intro i j
    simp only [pair,blocks,sizes,getPack,← Nat.mul_assoc]
    exact ordered ht hc i j

/-- Equality at 42 forces one of the 29 specified profiles. The permutation
    acts from the table's color indices to the original color indices. -/
theorem packingProfile (h : Packing P L A) (hl : L.length = 42) :
    ∃ (x y : G → β) (c : V G) (I : K → List G) (p : Table) (f : Relabel),
      Paired P (fun r s => inner L (A r) (A s)) x y ∧
      (∀ i, ClassOf c i (I i)) ∧ p ∈ tables ∧ Perm f ∧
      (sizes I).act f = p.n ∧
      ∀ s, freq L (fun b =>
        (blocks I (fun i => A (x i)) (fun i => A (y i)) b).act f) s = p.mult s := by
  obtain ⟨x,y,c,t,hn,hw,hq,hz⟩ := packingColors h hl
  let J := fun i => Classical.choose (classes c i)
  have hc : ∀ i, ClassOf c i (J i) := fun i => Classical.choose_spec (classes c i)
  obtain ⟨p,hp,f,hf,hs,hm⟩ := classify (toInstance h hl t hc hz)
    (histogram hc hn hw hq) coverage
  exact ⟨x,y,c,J,p,f,t,hc,hp,hf,hs,hm⟩

#print axioms packingProfile
end Profiles
