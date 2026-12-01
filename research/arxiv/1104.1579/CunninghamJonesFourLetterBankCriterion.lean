import CunninghamJonesFourLetterKernelSlices

/-! Full four-letter action from independent quadratic characters and a maximal three-part. -/
namespace CunninghamChain.JonesQuarticBanks
open Finset Equiv.Perm
open scoped Classical
noncomputable section
variable {ι G : Type*} [Fintype ι] [Group G] [Finite G]

theorem even_slice (f : G →* (ι → Four)) (inj : Function.Injective f)
    (onto : ∀ i, Function.Surjective (fun g => f g i)) (N : Subgroup G) [N.Normal]
    (threes : 3^Fintype.card ι∣Nat.card N) (i : ι) (v : alternatingGroup (Fin 4)) :
    Pi.mulSingle i (v:Four)∈N.map f := by
  classical
  let embed := MonoidHom.mulSingle (fun _ : ι => Four) i
  let L := (N.map f).comap embed
  have le : alternatingGroup (Fin 4)≤L := by
    obtain ⟨x,cycle,rest⟩ := isolated_cycle f N inj threes i
    rw [←Equiv.Perm.closure_three_cycles_eq_alternating,Subgroup.closure_le]
    intro w hw
    obtain ⟨b,eq⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (cycle.cycleType.trans hw.symm))
    obtain ⟨g,hg⟩ := onto i b
    refine ⟨g*x.val*g⁻¹,Subgroup.Normal.conj_mem inferInstance _ x.property _,?_⟩
    funext j
    by_cases same : j=i
    · subst j
      simpa [embed,hg] using eq
    · simp [embed,same,rest j same]
  exact le v.property

theorem normal_order_lower (f : G →* (ι → Four)) (inj : Function.Injective f)
    (onto : ∀ i, Function.Surjective (fun g => f g i)) (N : Subgroup G) [N.Normal]
    (threes : 3^Fintype.card ι∣Nat.card N) : 12^Fintype.card ι≤Nat.card N := by
  classical
  let m (v : ι → alternatingGroup (Fin 4)) : N.map f :=
    ⟨fun i => (v i:Four),Subgroup.pi_mem_of_mulSingle_mem _ (fun i => even_slice f inj onto N threes i (v i))⟩
  have injm : Function.Injective m := by
    intro a b eq
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val eq) i)
  have le := (Nat.card_le_card_of_injective _ injm).trans (Nat.le_of_dvd Nat.card_pos (N.card_map_dvd f))
  simpa only [Nat.card_pi,card_even_letters,prod_const,card_univ] using le

theorem four_letter_criterion {Q : Type*} [Group Q] (f : G →* (ι → Four)) (inj : Function.Injective f)
    (onto : ∀ i, Function.Surjective (fun g => f g i)) (threes : 3^Fintype.card ι∣Nat.card G)
    (q : G →* Q) (surj : Function.Surjective q) (twos : Nat.card Q=2^Fintype.card ι) :
    Function.Bijective f ∧ Nat.card G=24^Fintype.card ι := by
  have mul := Subgroup.card_eq_card_quotient_mul_card_subgroup q.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q surj).toEquiv,twos] at mul
  have cop : (3^Fintype.card ι).Coprime (2^Fintype.card ι) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  rw [mul] at threes
  have low := normal_order_lower f inj onto q.ker (cop.dvd_of_dvd_mul_left threes)
  have all : 24^Fintype.card ι≤Nat.card G := by
    rw [mul,show (24:ℕ)=2*12 by decide,mul_pow]
    exact Nat.mul_le_mul_left _ low
  have ambient : Nat.card (ι → Four)=24^Fintype.card ι := by
    simp only [Nat.card_pi,card_four_letters,prod_const,card_univ]
  have eq := (Nat.card_le_card_of_injective _ inj).antisymm (ambient ▸ all)
  exact ⟨(Nat.bijective_iff_injective_and_card _).mpr ⟨inj,eq⟩,eq.trans ambient⟩

#print axioms even_slice
#print axioms four_letter_criterion
end
end CunninghamChain.JonesQuarticBanks
