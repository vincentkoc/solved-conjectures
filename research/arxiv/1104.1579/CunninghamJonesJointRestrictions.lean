import CunninghamJonesProductDegreeUpper

/-! Maximal compositum degree gives surjectivity onto the product of the actual factor groups. -/
namespace CunninghamChain.JonesJointFields
open Polynomial
open scoped Classical
noncomputable section
variable {F ι : Type*} [Field F]

def jointRestriction (f : ι → F[X]) (A : Finset ι) :
    (∏ k∈A,f k).Gal →* ((i : A) → (f i).Gal) :=
  MonoidHom.pi (fun i => Gal.restrictDvd (Finset.dvd_prod_of_mem f i.2))

theorem jointRestriction_injective (f : ι → F[X]) (A : Finset ι) (nz : (∏ k∈A,f k)≠0) :
    Function.Injective (jointRestriction f A) := by
  let q := ∏ k∈A,f k
  let E := q.SplittingField
  intro u v eq
  apply Gal.ext
  intro x hx
  have hits := (mem_rootSet_of_ne nz).mp hx
  change (aeval x) (∏ k∈A,f k)=0 at hits
  rw [map_prod,Finset.prod_eq_zero_iff] at hits
  obtain ⟨k,hk,root⟩ := hits
  let dv : f k∣q := Finset.dvd_prod_of_mem f hk
  have fn := ne_zero_of_dvd_ne_zero nz dv
  let : Fact (((f k).map (algebraMap F E)).Splits) :=
    ⟨(SplittingField.splits q).of_dvd (Polynomial.map_ne_zero nz) ((map_dvd_map' _).mpr dv)⟩
  have same : Gal.restrictDvd dv u=Gal.restrictDvd dv v := congrFun eq ⟨k,hk⟩
  rw [Gal.restrictDvd_def,dif_neg nz] at same
  let y : (f k).rootSet E := ⟨x,(mem_rootSet_of_ne fn).mpr root⟩
  exact (Gal.restrict_smul (p:=f k) u y).symm.trans ((congrArg (fun a : (f k).Gal => (a • y).val) same).trans
    (Gal.restrict_smul (p:=f k) v y))

theorem jointRestriction_bijective [CharZero F] (f : ι → F[X]) (A : Finset ι)
    (nz : (∏ k∈A,f k)≠0) {n : ℕ} (deg : ∀ i∈A,(f i).natDegree≤n)
    (rank : Module.finrank F (∏ k∈A,f k).SplittingField=n.factorial^A.card) :
    Function.Bijective (jointRestriction f A) := by
  have inj := jointRestriction_injective f A nz
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨inj,le_antisymm (Nat.card_le_card_of_injective _ inj) ?_⟩
  rw [←splitting_rank_eq_card,rank,Nat.card_pi]
  calc
    _ ≤ ∏ _i : A,n.factorial := Finset.prod_le_prod' (fun i _ => by
      rw [←splitting_rank_eq_card];exact (rank_le_factorial _).trans (Nat.factorial_le (deg _ i.2)))
    _ = _ := by simp

#print axioms jointRestriction_injective
#print axioms jointRestriction_bijective
end
end CunninghamChain.JonesJointFields
