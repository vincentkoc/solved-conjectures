import Green33AsymmetricOrderGap
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A difference of long order cannot saturate a small sum fiber. -/
namespace Green33LongShift
open Finset Green33AsymmetricGap Green33ReflectionRigidity Green33Multiplicity
open Green33SidonProfile
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A nonempty finite set closed under subtraction of t contains a whole t-orbit. -/
theorem orbit_bound (F : Finset G) (t : G) (ne : F.Nonempty)
    (closed : ∀ x∈F, x-t∈F) : addOrderOf t≤F.card := by
  obtain ⟨x,hx⟩ := ne
  have all_mem (j : ℕ) : x-j•t∈F := by
    induction j with
    | zero => simpa using hx
    | succ j ih => simpa [succ_nsmul,sub_add_eq_sub_sub] using closed _ ih
  apply le_card_of_inj_on_range (fun j : ℕ => x-j•t) (fun i _ => all_mem i)
  intro i hi j hj h
  exact nsmul_injOn_Iio_addOrderOf hi hj (sub_right_injective h)

/-- Count ordered pairs of distinct starts whose crossed endpoints sum to s. -/
def starts (C : Finset G) (t : G) := C.filter fun a => a-t∈C
def shiftedPairs (C : Finset G) (t s : G) :=
  (starts C t).offDiag.filter fun p => p.1+p.2-t=s

private theorem swap_mem (C : Finset G) (t s : G) {p : G×G}
    (hp : p∈shiftedPairs C t s) : p.swap∈shiftedPairs C t s := by
  obtain ⟨o,e⟩ := mem_filter.mp hp
  obtain ⟨l,r,neq⟩ := mem_offDiag.mp o
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨r,l,Ne.symm neq⟩,by simpa [add_comm] using e⟩

/-- Swapping the two distinct starts is a fixed-point-free involution. -/
theorem shifted_even [Fintype G] (C : Finset G) (t s : G) :
    Even (shiftedPairs C t s).card := by
  classical
  let rank := Fintype.equivFin G
  let X := shiftedPairs C t s
  let lt (p:G×G) := rank p.1 < rank p.2
  have rev {p:G×G} (hp:p∈X) : lt p.swap ↔ ¬lt p := by
    have neq := (mem_offDiag.mp (mem_filter.mp hp).1).2.2
    change rank p.2 < rank p.1 ↔ ¬rank p.1 < rank p.2
    have z := rank.injective.ne neq
    omega
  have eq : (X.filter lt).card=(X.filter (fun p => ¬lt p)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨m,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨swap_mem C t s m,fun x => (rev m).mp x h⟩
    · intro p hp
      obtain ⟨m,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨swap_mem C t s m,(rev m).mpr h⟩
    · intro p _;rfl
    · intro p _;rfl
  change Even X.card
  exact ⟨(X.filter lt).card,by have h := X.card_filter_add_card_filter_not lt;omega⟩

private theorem start_mem (C : Finset G) (t s : G) {p : G×G} (h:p∈shiftedPairs C t s) :
    p.1∈reflectedPart C s ∧ p.1-t∈reflectedPart C s := by
  obtain ⟨o,e⟩ := mem_filter.mp h
  obtain ⟨l,r,_⟩ := mem_offDiag.mp o
  obtain ⟨a,at'⟩ := mem_filter.mp l
  obtain ⟨b,bt⟩ := mem_filter.mp r
  change p.1+p.2-t=s at e
  exact ⟨mem_filter.mpr ⟨a,by rw [←e,show p.1+p.2-t-p.1=p.2-t by abel];exact bt⟩,
    mem_filter.mpr ⟨at',by rw [←e,show p.1+p.2-t-(p.1-t)=p.2 by abel];exact b⟩⟩

theorem first_inj (C : Finset G) (t s : G) :
    Set.InjOn Prod.fst (shiftedPairs C t s : Set (G×G)) := by
  rintro ⟨a,b⟩ ha ⟨v,w⟩ hv h
  change a=v at h
  subst v
  have e := (mem_filter.mp ha).2.trans (mem_filter.mp hv).2.symm
  exact Prod.ext rfl (add_left_cancel (sub_left_injective e))

theorem shifted_le (C : Finset G) (t s : G) :
    (shiftedPairs C t s).card≤reps C s := by
  rw [←card_reflectedPart]
  exact card_le_card_of_injOn Prod.fst (fun _ hp => (start_mem C t s hp).1) (first_inj C t s)

/-- On small fibers the difference incidence costs at most two units per
excess unordered representation. -/
theorem low_shift [Fintype G] (C : Finset G) (t s : G) (low : reps C s<addOrderOf t) :
    (shiftedPairs C t s).card≤2*(unorderedReps C s-1) := by
  let F := reflectedPart C s
  let X := shiftedPairs C t s
  by_cases empty : F=∅
  · have z : reps C s=0 := by rw [←card_reflectedPart];change F.card=0;simp [empty]
    exact (shifted_le C t s).trans (by rw [z];omega)
  have ne := nonempty_iff_ne_empty.mpr empty
  have miss : ∃ x∈F, x-t∉F := by
    by_contra! closed
    have z := orbit_bound F t ne closed
    rw [←card_reflectedPart] at low
    change F.card<addOrderOf t at low
    omega
  obtain ⟨x,hx,bad⟩ := miss
  have z : X.card≤(F.erase x).card := by
    apply card_le_card_of_injOn Prod.fst _ (first_inj C t s)
    intro p hp
    exact mem_erase.mpr ⟨fun e => bad (e ▸ (start_mem C t s hp).2),(start_mem C t s hp).1⟩
  have e := card_erase_add_one hx
  have f : F.card=reps C s := card_reflectedPart C s
  have ⟨j,jh⟩ := shifted_even C t s
  have cap := twice_unordered C s
  change X.card=j+j at jh
  change X.card≤2*(unorderedReps C s-1)
  omega

#print axioms orbit_bound
#print axioms shifted_even
#print axioms first_inj
#print axioms shifted_le
#print axioms low_shift
end Green33LongShift
