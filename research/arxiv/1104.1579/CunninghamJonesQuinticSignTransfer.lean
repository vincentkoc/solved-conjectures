import CunninghamJonesOddPermutationGenerators
import CunninghamJonesSignedSubdirectProducts

/-! Every surjective quadratic character on a group isomorphic to the
permutations of four or five letters has the required sign properties. -/
namespace CunninghamChain.QuinticBanks
open Equiv Equiv.Perm Subgroup
noncomputable section

theorem data_of_equiv {G : Type*} [Group G] {n : ℕ}
    (e : G ≃* Perm (Fin n)) (χ : G →* ℤˣ) (onto : Function.Surjective χ)
    (even : (sign : Perm (Fin n) →* ℤˣ).ker≤commutator (Perm (Fin n))) (w : OddWitness n) :
    SignData G χ := by
  have eq := eq_sign_of_surjective_hom (s:=χ.comp e.symm.toMonoidHom) (onto.comp e.symm.surjective)
  have same (x : G) : χ x=sign (e x) := by simpa using DFunLike.congr_fun eq (e x)
  constructor
  · intro x hx
    have con : e x∈commutator (Perm (Fin n)) := even (by change sign (e x)=1;rw [←same];exact hx)
    have map := map_commutator_eq G e.toMonoidHom
    rw [MonoidHom.range_eq_top.mpr e.surjective] at map
    obtain ⟨y,hy,eq⟩ := (map.symm ▸ con : e x∈(commutator G).map e.toMonoidHom)
    exact e.injective eq ▸ hy
  · rintro N normal ⟨x,hx,odd⟩
    let M := N.map e.toMonoidHom
    have all : M=⊤ := normal_odd_top w M (normal.map _ e.surjective)
      ⟨e x,⟨x,hx,rfl⟩,(same x) ▸ odd⟩
    apply top_unique
    intro y _
    obtain ⟨z,hz,eq⟩ := (all ▸ Subgroup.mem_top (e y) : e y∈M)
    exact e.injective eq ▸ hz

theorem symmetric_sign_data {G : Type*} [Group G] (χ : G →* ℤˣ) (onto : Function.Surjective χ)
    (group : Nonempty (G ≃* Perm (Fin 4)) ∨ Nonempty (G ≃* Perm (Fin 5))) : SignData G χ := by
  rcases group with e|e
  · exact data_of_equiv e.some χ onto four_even_commutator four_witness
  · exact data_of_equiv e.some χ onto five_even_commutator five_witness

#print axioms symmetric_sign_data
end
end CunninghamChain.QuinticBanks
