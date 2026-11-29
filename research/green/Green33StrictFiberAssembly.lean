import Green33CyclicFiberAssembly
import Green33ApproximateCovers

/-! Distinct quotient labels or kernel coordinates give distinct lifted
summands. One exceptional doubled point costs at most two extra labels. -/
namespace Green33AllCofactorRepair
open Finset Green33ApproximateCovers
open scoped Pointwise
variable {M P : ℕ+}

theorem place_injective {a b : ZMod M} {s t : ZMod P}
    (eq : place a s = place b t) : a=b ∧ s=t := by
  have bound (c : ZMod M) (u : ZMod P) : c.val+M.val*u.val < (M*P).val := by
    change _ < M.val*P.val
    calc
      _ < M.val+M.val*u.val := Nat.add_lt_add_right c.val_lt _
      _ = M.val*(u.val+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left M.val u.val_lt
  have equal := ((ZMod.natCast_eq_natCast_iff ..).mp eq).eq_of_lt_of_lt (bound a s) (bound b t)
  have rem := congrArg (· % M.val) equal
  have same : a.val=b.val := by simpa [Nat.add_mod, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] using rem
  rw [same] at equal
  exact ⟨ZMod.val_injective _ same,ZMod.val_injective _
    (Nat.eq_of_mul_eq_mul_left M.pos (Nat.add_left_cancel equal))⟩

theorem assemble_strict {J : Type*} [Fintype J] [DecidableEq J] (a : ZMod M)
    (large : 2 < (M*P).val) (label : J → ZMod M) (F : J → Finset (ZMod P))
    (fills : ∀ z, ∃ i j, label i+label j=z ∧ ∀ y, ∃ s ∈ F i, ∃ t ∈ F j, s+t=y ∧
      ((label i ≠ label j ∨ s ≠ t) ∨ (label i=a ∧ label j=a ∧ y=0))) :
    ∃ B : Finset (ZMod (M*P)), strictSums B=univ ∧ B.card≤(∑ i,(F i).card)+2 := by
  let C : Finset (ZMod (M*P)) := univ.biUnion fun i => (F i).image (place (label i))
  let v := place (P:=P) a 0
  let B := insert (v+1) (insert (v-1) C)
  have base : C⊆B := (subset_insert ..).trans (subset_insert ..)
  have member (i : J) {s : ZMod P} (hs : s∈F i) : place (label i) s∈B :=
    base (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hs⟩)
  have size : C.card ≤ ∑ i,(F i).card := card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  have different : v+1 ≠ v-1 := by
    intro eq
    have zero : ((2:ℕ):ZMod (M*P))=0 := by push_cast; linear_combination eq
    have divis := (ZMod.natCast_eq_zero_iff ..).mp zero
    exact (Nat.not_dvd_of_pos_of_lt (by decide) large) divis
  refine ⟨B,eq_univ_of_forall ?_,?_⟩
  · intro x
    obtain ⟨i,j,hit,digits⟩ := fills (x.val:ZMod M)
    obtain ⟨y,converts⟩ := fiber_target x _ _ hit
    obtain ⟨s,hs,t,ht,eq,ne|⟨li,lj,yz⟩⟩ := digits y
    · apply mem_strictSums.mpr
      refine ⟨_,member i hs,_,member j ht,fun same => ?_,converts _ _ eq⟩
      obtain ⟨labels,coordinates⟩ := place_injective same
      exact ne.elim (· labels) (· coordinates)
    · apply mem_strictSums.mpr
      refine ⟨v+1,mem_insert_self ..,v-1,mem_insert_of_mem (mem_insert_self ..),different,?_⟩
      rw [li,lj,yz] at converts
      calc
        v+1+(v-1) = v+v := by abel
        _ = x := converts 0 0 (add_zero 0)
  · have first := card_insert_le (v-1) C
    have second := card_insert_le (v+1) (insert (v-1) C)
    dsimp only [B]
    omega

#print axioms place_injective
#print axioms assemble_strict
end Green33AllCofactorRepair
