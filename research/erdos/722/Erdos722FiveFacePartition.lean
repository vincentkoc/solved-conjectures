import Erdos722FiveFaceFlagCounts

/-! Partition the blocks outside a distinguished five-point block by their
empty or singleton intersection with a prescribed four-point face. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped Classical BigOperators
noncomputable section

theorem external_face_partition {v k : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign 2 k) {A U : Finset (Fin v)} (ha : A∈D) (sub : U⊆A)
    (large : 2≤U.card) :
    (traceFibre D U ∅).card+(∑ R∈U.powersetCard 1,(traceFibre D U R).card)+1=D.card := by
  classical
  let rows := insert ∅ (U.powersetCard 1)
  have cover : ∀ B∈D.erase A,B∩U∈rows := by
    intro B h
    obtain ⟨ne,hb⟩ := mem_erase.mp h
    have le := external_face_trace_le_one design ha hb ne sub
    by_cases no : B∩U=∅
    · exact mem_insert.mpr (Or.inl no)
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr no)
      exact mem_insert.mpr (Or.inr (mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩))
  have fibre {R : Finset (Fin v)} (small : R.card≤1) :
      (D.erase A).filter (fun B => B∩U=R)=traceFibre D U R := by
    ext B
    constructor
    · intro h
      obtain ⟨inD,tr⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_erase.mp inD).2,tr⟩
    · intro h
      obtain ⟨hb,tr⟩ := mem_filter.mp h
      have ne : B≠A := by
        rintro rfl
        rw [inter_eq_right.mpr sub] at tr
        have c := congrArg card tr
        omega
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hb⟩,tr⟩
  have total := card_eq_sum_card_fiberwise cover
  change (D.erase A).card=∑ R∈insert ∅ (U.powersetCard 1),((D.erase A).filter (fun B => B∩U=R)).card at total
  rw [sum_insert (by simp),fibre (by simp : (∅ : Finset (Fin v)).card≤1)] at total
  have eqsum := sum_congr rfl (fun R (hr : R∈U.powersetCard 1) =>
    congrArg card (fibre (mem_powersetCard.mp hr).2.le))
  rw [eqsum] at total
  have dec := card_erase_add_one ha
  omega

theorem five_total_block_count {v : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign 2 5) :
    20*D.card=v*(v-1) := by
  have flags := IntegralDesign.flag_count design (∅ : Finset (Fin v)) (by simp)
  have allB : 10*D.card=v.choose 2 := by simpa [show Nat.choose 5 2=10 by decide] using flags
  have two : 2*v.choose 2=v*(v-1) := by
    simpa [Nat.descFactorial_succ,Nat.factorial,mul_comm] using (Nat.descFactorial_eq_factorial_mul_choose v 2).symm
  omega

theorem five_face_rows {v : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign 2 5)
    {A U : Finset (Fin v)} (ha : A∈D) (sub : U⊆A) (face : U.card=4) (hv : 21≤v) :
    let s := (v-5)/4
    (∀ R∈U.powersetCard 1,(traceFibre D U R).card=s) ∧
      4*s=v-5 ∧ 20*(traceFibre D U ∅).card=(v-5)*(v-16) := by
  dsimp
  have one {R : Finset (Fin v)} (hr : R∈U.powersetCard 1) :
      4*((traceFibre D U R).card+1)=v-1 := by
    obtain ⟨inside,sz⟩ := mem_powersetCard.mp hr
    obtain ⟨x,rfl⟩ := card_eq_one.mp sz
    exact singleton_face_flag_count design ha sub (by omega) (singleton_subset_iff.mp inside)
  have single : ∀ R∈U.powersetCard 1,(traceFibre D U R).card=(v-5)/4 :=
    fun _ hr => by have h := one hr;omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<U.card by omega)
  have through := singleton_face_flag_count design ha sub (by omega) hx
  have sr : 4*((v-5)/4)=v-5 := by omega
  refine ⟨single,sr,?_⟩
  have part := external_face_partition design ha sub (by omega)
  rw [sum_congr rfl single] at part
  simp only [sum_const,card_powersetCard,Nat.choose_one_right,face,nsmul_eq_mul] at part
  have blocks := five_total_block_count design
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hv
  simp only [show 21+w-5=w+16 by omega,show 21+w-16=w+5 by omega,
    show 21+w-1=w+20 by omega] at *
  nlinarith

#print axioms external_face_partition
#print axioms five_total_block_count
#print axioms five_face_rows
end
end Erdos722.CyclicPacking
