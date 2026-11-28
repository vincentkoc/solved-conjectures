import Green51SmallWitnesses

/-! # Checking extra binary columns against a coordinate simplex -/

open Finset Green50Downsets Green50Sharp
open scoped Classical Pointwise
namespace Green51SystematicChecks
local notation "F" => ZMod 2

def point (n a : ℕ) : Cube n := fun i => if a.testBit i.val then 1 else 0

/-- Decode a list of binary labels in dimension `n`. -/
def rows (n : ℕ) : List ℕ → Finset (Cube n)
  | [] => ∅
  | r::rs => insert (point n r) (rows n rs)

/-- Membership of a decoded list is witnessed by an input mask. -/
theorem mem_rows {n : ℕ} {x : Cube n} (rs : List ℕ) :
    x ∈ rows n rs ↔ ∃ v ∈ rs, point n v = x := by
  induction rs with
  | nil => simp [rows]
  | cons v rs ih =>
    rw [rows, mem_insert, ih]
    constructor
    · rintro (rfl | ⟨w, hw, eq⟩)
      · exact ⟨v, List.mem_cons_self, rfl⟩
      · exact ⟨w, List.mem_cons_of_mem v hw, eq⟩
    · rintro ⟨w, hw, eq⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl eq.symm
      · exact Or.inr ⟨w, hw, eq⟩

protected theorem point_xor (n v r : ℕ) : point n (v ^^^ r)=point n v+point n r := by
  funext i
  cases h:v.testBit i.val <;> cases j:r.testBit i.val <;>
    simp [point,Nat.testBit_xor,h,j,show (1:F)+1=0 by decide]

def bitCount (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bitCount v n + if v.testBit n then 1 else 0

private theorem bitCount_sum (v n : ℕ) :
    (∑ i:Fin n, if v.testBit i.val then 1 else 0)=bitCount v n := by
  induction n with
  | zero => simp [bitCount]
  | succ n ih => simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,bitCount,ih]

theorem point_weight (n v : ℕ) : (supp (point n v)).card=bitCount v n := by
  rw [←bitCount_sum,supp,card_filter]
  apply sum_congr rfl
  intro i _
  cases h : v.testBit i.val <;> simp [point,h]

/-- Exclude low-weight cancellations of the extra columns with unit labels. -/
def test (n v k : ℕ) : List ℕ → Bool
  | [] => decide (k=0 ∨ 6<k+bitCount v n)
  | r::rs => test n v k rs && test n (v ^^^ r) (k+1) rs

/-- Every subset of the extra columns passes the corresponding weight bound. -/
theorem test_sound (n : ℕ) (rs : List ℕ) (v k : ℕ) (ok : test n v k rs=true)
    (U : Finset (Cube n)) (sub : U⊆rows n rs) :
    k+U.card=0 ∨ 6<k+U.card+(supp (point n v+∑ u∈U,u)).card := by
  induction rs generalizing v k U with
  | nil =>
    have e : U=∅ := subset_empty.mp sub
    subst U
    simpa [test,point_weight] using ok
  | cons r rs ih =>
    have both : test n v k rs=true ∧ test n (v ^^^ r) (k+1) rs=true := by simpa [test] using ok
    obtain ⟨left,right⟩ := both
    by_cases h : point n r∈U
    · have rest : U.erase (point n r)⊆rows n rs := by
        intro u hu
        exact (mem_insert.mp (sub (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1
      have bound := ih (v ^^^ r) (k+1) right (U.erase (point n r)) rest
      have count : k+1+(U.erase (point n r)).card=k+U.card := by
        have := card_erase_add_one h; omega
      have sum : point n r+(∑ u∈U.erase (point n r),u)=∑ u∈U,u := U.add_sum_erase id h
      rw [count,Green51SystematicChecks.point_xor,add_assoc (point n v),sum] at bound
      exact bound
    · apply ih v k left U
      intro u hu
      exact (mem_insert.mp (sub hu)).resolve_left (fun e => h (e ▸ hu))

/-- The executable checks exclude four- and six-point zero sums in the union
of two decoded lists. The first list is supported on the coordinate simplex. -/
theorem no_short_sum (n : ℕ) (units extra : List ℕ)
    (light : units.all (fun v => decide ((supp (point n v)).card ≤ 1)) = true)
    (ok : test n 0 0 extra = true) (T : Finset (Cube n))
    (sub : T ⊆ rows n units ∪ rows n extra) (size : T.card = 4 ∨ T.card = 6) :
    (∑ x ∈ T, x) ≠ 0 := by
  have heavy (U : Finset (Cube n)) (inc : U ⊆ rows n extra) (non : U.Nonempty) :
      6 < U.card + (supp (∑ u ∈ U, u)).card := by
    have bound := test_sound n extra 0 0 ok U inc
    have z : point n 0 = 0 := by funext i; simp [point]
    simpa only [Nat.zero_add, z, zero_add, ne_of_gt (card_pos.mpr non), false_or] using bound
  have small : rows n units ⊆ ball n 1 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := (mem_rows units).mp hx
    exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true (List.all_eq_true.mp light v hv)⟩
  exact Green51SmallWitnesses.add_labels_of_distance _ heavy T
    (sub.trans (union_subset_union small Subset.rfl)) size

end Green51SystematicChecks
#print axioms Green51SystematicChecks.test_sound
#print axioms Green51SystematicChecks.point_xor
#print axioms Green51SystematicChecks.point_weight
#print axioms Green51SystematicChecks.mem_rows
#print axioms Green51SystematicChecks.no_short_sum
