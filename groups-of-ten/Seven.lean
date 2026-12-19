import Design27
open Design27
namespace Seven

abbrev Pt := Fin 70
def IsDesign (B : List (List Pt)) : Prop :=
  B.length = 210 ∧ (∀ b ∈ B, b.length = 5 ∧ Nodup b) ∧
  (∀ x y : Pt, x ≠ y →
    (B.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      if x.val % 7 = y.val % 7 then 0 else 1)

def code (p : Pt × Pt) := 70*p.1.val+p.2.val
theorem inj (a b : Pt × Pt) : code a = code b → a = b := by
  intro h
  unfold code at h
  apply Prod.ext <;> apply Fin.ext <;> omega

def row (b : List Pt) :=
  ((orderedPairs b).filter (fun p => decide (p.1 ≠ p.2))).map code
def goal := (ascRangeAux 0 4900).filter fun k => (k/70)%7 != k%70%7

theorem tally (b : List Pt) (h : Nodup b) (x y : Pt) (ne : x ≠ y) :
    countNat (row b) (code (x,y)) = if x ∈ b ∧ y ∈ b then 1 else 0 := by
  have H : Nodup (row b) :=
    nodup_map_of_inj inj (nodup_filter _ _ (nodup_orderedPairs h))
  rw [countNat_of_nodup H]
  unfold row
  simp only [mem_map_iff_of_inj inj, List.mem_filter, mem_orderedPairs,decide_eq_true_eq,ne, and_true]
  simp [ne]

theorem tallyAll (B : List (List Pt)) (h : ∀ b ∈ B, b.length = 5 ∧ Nodup b)
    (x y : Pt) (ne : x ≠ y) :
    (B.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
      countNat (bindL B row) (code (x,y)) := by
  induction B with
  | nil => rfl
  | cons b l ih =>
    rw [bindL, countNat_append, tally b (h b (by simp)).2 x y ne,
      ← ih (fun c hc => h c (by simp [hc]))]
    by_cases hx : x ∈ b <;> by_cases hy : y ∈ b <;> simp [List.filter,hx,hy,Nat.add_comm]

def test (r : Nat) (l : List Nat) := l.filter (fun k => k / 700 == r)
theorem kept (l : List Nat) (k : Nat) :
    countNat (test (k/700) l) k = countNat l k := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases e : a = k
    · subst a
      simp [test,List.filter,countNat_cons] at ih ⊢
      rw [ih]
    · cases h : (a/700 == k/700) <;>
        simp [test,List.filter,h,countNat_cons,e] at ih ⊢ <;> exact ih

def matchesAt (B : List (List Pt)) (r : Nat) :=
  msortFuel 10 (test r (bindL B row)) == test r goal
theorem certify (B : List (List Pt)) (len : B.length = 210)
    (shape : B.all (fun b => b.length == 5 && isNodup b) = true)
    (sortOK : ∀ r : Nat, r < 7 → matchesAt B r = true) : IsDesign B := by
  have hb : ∀ b ∈ B, b.length = 5 ∧ Nodup b := by
    intro b hx
    have hh := List.all_eq_true.mp shape b hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact ⟨hh.1,nodup_of_isNodup b hh.2⟩
  refine ⟨len,hb,?_⟩
  intro x y ne
  have hh : code (x,y)/700 < 7 := by unfold code; omega
  have hs := (beq_iff_eq _ _).mp (show (msortFuel 10 (test (code (x,y)/700) (bindL B row)) == test (code (x,y)/700) goal) = true from sortOK _ hh)
  have hg : Nodup goal := nodup_filter _ _ (nodup_ascRangeAux 0 4900)
  rw [tallyAll B hb x y ne, ← kept, ← countNat_msortFuel 10, hs, kept, countNat_of_nodup hg]
  have hm : code (x,y) ∈ goal ↔ x.val % 7 ≠ y.val % 7 := by
    simp only [goal,List.mem_filter,mem_ascRangeAux,bne_iff_ne,code]
    have hq : (70*x.val+y.val)/70 = x.val := by omega
    have hr : (70*x.val+y.val)%70 = y.val := by omega
    rw [hq,hr]
    omega
  by_cases e : x.val % 7 = y.val % 7 <;> simp [hm,e]

def blocks : List (List Pt) := [[0, 1, 9, 32, 45], [4, 7, 8, 16, 52], [11, 14, 15, 23, 59], [18, 21, 22, 30, 66], [2, 25, 28, 29, 38], [1, 2, 7, 47, 66], [8, 9, 14, 38, 54], [15, 16, 21, 45, 61], [22, 23, 28, 52, 68], [0, 29, 30, 40, 59], [0, 2, 8, 11, 68], [7, 9, 15, 18, 40], [14, 16, 22, 25, 47], [21, 23, 29, 32, 54], [1, 4, 28, 30, 61], [3, 11, 30, 36, 42], [2, 10, 18, 43, 49], [9, 17, 25, 50, 56], [16, 24, 32, 57, 63], [4, 23, 31, 35, 64], [3, 4, 9, 33, 43], [5, 10, 11, 16, 50], [12, 17, 18, 23, 57], [19, 24, 25, 30, 64], [2, 26, 31, 32, 36], [4, 10, 12, 36, 63], [11, 17, 19, 35, 43], [18, 24, 26, 42, 50], [25, 31, 33, 49, 57], [3, 5, 32, 56, 64], [5, 28, 37, 43, 45], [0, 12, 44, 50, 52], [7, 19, 51, 57, 59], [14, 26, 58, 64, 66], [21, 33, 36, 38, 65], [12, 37, 38, 46, 64], [19, 36, 44, 45, 53], [26, 43, 51, 52, 60], [33, 50, 58, 59, 67], [5, 39, 57, 65, 66], [5, 7, 38, 44, 67], [12, 14, 39, 45, 51], [19, 21, 46, 52, 58], [26, 28, 53, 59, 65], [0, 33, 37, 60, 66], [29, 35, 39, 44, 47], [1, 42, 46, 51, 54], [8, 49, 53, 58, 61], [15, 56, 60, 65, 68], [22, 37, 40, 63, 67], [8, 31, 39, 40, 42], [3, 15, 46, 47, 49], [10, 22, 53, 54, 56], [17, 29, 60, 61, 63], [1, 24, 35, 67, 68], [10, 35, 40, 46, 65], [17, 37, 42, 47, 53], [24, 44, 49, 54, 60], [31, 51, 56, 61, 67], [3, 39, 58, 63, 68], [1, 6, 19, 38, 60], [6, 8, 26, 45, 67], [6, 15, 33, 39, 52], [5, 6, 22, 46, 59], [6, 12, 29, 53, 66], [2, 3, 6, 14, 61], [6, 9, 10, 21, 68], [6, 16, 17, 28, 40], [0, 6, 23, 24, 47], [6, 7, 30, 31, 54], [6, 18, 36, 37, 56], [6, 25, 43, 44, 63], [6, 32, 35, 50, 51], [4, 6, 42, 57, 58], [6, 11, 49, 64, 65], [0, 3, 13, 51, 53], [7, 10, 13, 58, 60], [13, 14, 17, 65, 67], [13, 21, 24, 37, 39], [13, 28, 31, 44, 46], [13, 25, 36, 59, 68], [13, 32, 40, 43, 66], [4, 13, 38, 47, 50], [11, 13, 45, 54, 57], [13, 18, 52, 61, 64], [1, 13, 23, 33, 56], [5, 8, 13, 30, 63], [2, 12, 13, 15, 35], [9, 13, 19, 22, 42], [13, 16, 26, 29, 49], [2, 20, 21, 57, 67], [9, 20, 28, 39, 64], [0, 16, 20, 36, 46], [7, 20, 23, 43, 53], [14, 20, 30, 50, 60], [20, 32, 37, 59, 61], [4, 20, 44, 66, 68], [11, 20, 38, 40, 51], [18, 20, 45, 47, 58], [20, 25, 52, 54, 65], [1, 5, 17, 20, 49], [8, 12, 20, 24, 56], [15, 19, 20, 31, 63], [3, 20, 22, 26, 35], [10, 20, 29, 33, 42], [3, 27, 28, 57, 60], [0, 10, 27, 64, 67], [7, 17, 27, 36, 39], [14, 24, 27, 43, 46], [21, 27, 31, 50, 53], [4, 15, 27, 37, 54], [11, 22, 27, 44, 61], [18, 27, 29, 51, 68], [1, 25, 27, 40, 58], [8, 27, 32, 47, 65], [23, 26, 27, 38, 63], [27, 30, 33, 35, 45], [2, 5, 27, 42, 52], [9, 12, 27, 49, 59], [16, 19, 27, 56, 66], [4, 5, 21, 34, 51], [11, 12, 28, 34, 58], [0, 18, 19, 34, 65], [7, 25, 26, 34, 37], [14, 32, 33, 34, 44], [3, 23, 34, 40, 50], [10, 30, 34, 47, 57], [2, 17, 34, 54, 64], [9, 24, 34, 36, 61], [16, 31, 34, 43, 68], [22, 34, 38, 39, 49], [29, 34, 45, 46, 56], [1, 34, 52, 53, 63], [8, 34, 35, 59, 60], [15, 34, 42, 66, 67], [5, 24, 29, 41, 58], [1, 12, 31, 41, 65], [3, 8, 19, 37, 41], [10, 15, 26, 41, 44], [17, 22, 33, 41, 51], [21, 40, 41, 60, 64], [28, 36, 41, 47, 67], [0, 39, 41, 43, 54], [7, 41, 46, 50, 61], [14, 41, 53, 57, 68], [16, 18, 35, 38, 41], [23, 25, 41, 42, 45], [30, 32, 41, 49, 52], [2, 4, 41, 56, 59], [9, 11, 41, 63, 66], [4, 22, 24, 48, 65], [11, 29, 31, 37, 48], [1, 3, 18, 44, 48], [8, 10, 25, 48, 51], [15, 17, 32, 48, 58], [14, 36, 40, 48, 52], [21, 43, 47, 48, 59], [28, 48, 50, 54, 66], [0, 38, 48, 57, 61], [7, 45, 48, 64, 68], [26, 30, 39, 48, 56], [2, 33, 46, 48, 63], [5, 9, 35, 48, 53], [12, 16, 42, 48, 60], [19, 23, 48, 49, 67], [0, 22, 31, 55, 58], [3, 7, 29, 55, 65], [1, 10, 14, 37, 55], [8, 17, 21, 44, 55], [15, 24, 28, 51, 55], [2, 19, 39, 50, 55], [9, 26, 46, 55, 57], [16, 33, 53, 55, 64], [5, 23, 36, 55, 60], [12, 30, 43, 55, 67], [25, 35, 55, 61, 66], [32, 38, 42, 55, 68], [4, 40, 45, 49, 55], [11, 47, 52, 55, 56], [18, 54, 55, 59, 63], [0, 5, 15, 25, 62], [7, 12, 22, 32, 62], [4, 14, 19, 29, 62], [1, 11, 21, 26, 62], [8, 18, 28, 33, 62], [2, 24, 40, 53, 62], [9, 31, 47, 60, 62], [3, 16, 54, 62, 67], [10, 23, 39, 61, 62], [17, 30, 46, 62, 68], [35, 37, 52, 57, 62], [42, 44, 59, 62, 64], [36, 49, 51, 62, 66], [38, 43, 56, 58, 62], [45, 50, 62, 63, 65], [0, 4, 17, 26, 69], [7, 11, 24, 33, 69], [5, 14, 18, 31, 69], [3, 12, 21, 25, 69], [10, 19, 28, 32, 69], [1, 16, 39, 59, 69], [8, 23, 46, 66, 69], [15, 30, 38, 53, 69], [2, 22, 45, 60, 69], [9, 29, 52, 67, 69], [35, 36, 54, 58, 69], [42, 43, 61, 65, 69], [37, 49, 50, 68, 69], [40, 44, 56, 57, 69], [47, 51, 63, 64, 69]]
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
theorem chunk0 : matchesAt blocks 0 = true := by decide
theorem chunk1 : matchesAt blocks 1 = true := by decide
theorem chunk2 : matchesAt blocks 2 = true := by decide
theorem chunk3 : matchesAt blocks 3 = true := by decide
theorem chunk4 : matchesAt blocks 4 = true := by decide
theorem chunk5 : matchesAt blocks 5 = true := by decide
theorem chunk6 : matchesAt blocks 6 = true := by decide
theorem verified : IsDesign blocks := by
  apply certify blocks (by decide) (by decide)
  intro r hr
  by_cases e : r = 0
  · subst r; exact chunk0
  by_cases e : r = 1
  · subst r; exact chunk1
  by_cases e : r = 2
  · subst r; exact chunk2
  by_cases e : r = 3
  · subst r; exact chunk3
  by_cases e : r = 4
  · subst r; exact chunk4
  by_cases e : r = 5
  · subst r; exact chunk5
  by_cases e : r = 6
  · subst r; exact chunk6
  omega
theorem exists_seven : ∃ B, IsDesign B := ⟨blocks,verified⟩
#print axioms exists_seven
end Seven
