import Green51ShortenedRelations
import Green51FifteenSection

/-! # Affine equivalence and permutations of the binary relation code -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection
open scoped Classical Pointwise
namespace Green51AffineCodeOrbits
local notation "F" => ZMod 2
variable {n : ℕ} {G : Type*} [AddCommGroup G] [Module F G] [FiniteDimensional F G] [DecidableEq G]

def Equivalent (C D : Submodule F (Cube n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ z : Cube n, z∈C ↔ (fun i => z (σ i))∈D

omit [FiniteDimensional F G] [DecidableEq G] in
private theorem augmented_affine (a : Fin n → G) (g : G ≃ₗ[F] G) (t : G) (z : Cube n) :
    augmented (fun i => g (a i)+t) z =
      ((augmented a z).1, g (augmented a z).2 + (augmented a z).1 • t) := by
  apply Prod.ext
  · simp [augmented,Fintype.linearCombination_apply,Prod.fst_sum]
  · simp [augmented,Fintype.linearCombination_apply,Prod.snd_sum,Prod.fst_sum,
      smul_add,sum_add_distrib,sum_smul]

/-- Coordinate permutations of the augmented kernel are exactly ambient affine
equivalences between injectively indexed point sets. -/
theorem orbit_iff (o : Fin n) (a b : Fin n → G) (ai : Function.Injective a) :
    (∃ (g : G ≃ₗ[F] G) (t : G), (univ.image a).image (fun x => g x+t) = univ.image b) ↔
    Equivalent (augmented a).ker (augmented b).ker := by
  classical
  constructor
  · rintro ⟨g,t,h⟩
    have each (i : Fin n) : ∃ j,b j=g (a i)+t := by
      have mem : g (a i)+t ∈ (univ.image a).image (fun x => g x+t) :=
        mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i))
      rw [h] at mem
      simpa using mem
    choose f hf using each
    have inj : Function.Injective f := by
      intro i j eq
      exact ai (g.injective (add_right_cancel ((hf i).symm.trans ((congrArg b eq).trans (hf j)))))
    let τ := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    refine ⟨τ.symm,fun z => ?_⟩
    change augmented a z=0 ↔ augmented b (fun i => z (τ.symm i))=0
    rw [←augmented_reindex b τ.symm]
    have tuple : (fun i => b (τ.symm.symm i))=(fun i => g (a i)+t) := funext hf
    rw [tuple,augmented_affine]
    constructor
    · intro eq; simp [eq]
    · intro eq
      have first : (augmented a z).1=0 := congrArg Prod.fst eq
      have second := congrArg Prod.snd eq
      apply Prod.ext first
      change (augmented a z).2=0
      apply g.injective
      simpa [first] using second
  · rintro ⟨σ,rel⟩
    have ker : (augmented a).ker=(augmented (fun i => b (σ.symm i))).ker := by
      ext z
      change augmented a z=0 ↔ augmented (fun i => b (σ.symm i)) z=0
      rw [augmented_reindex]
      exact rel z
    obtain ⟨g,t,map⟩ := affine_of_relations o a _ ker
    refine ⟨g,t,?_⟩
    rw [image_image]
    ext x
    simp only [mem_image,mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ.symm i,(map i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,by simpa using map (σ i)⟩

end Green51AffineCodeOrbits
#print axioms Green51AffineCodeOrbits.orbit_iff
