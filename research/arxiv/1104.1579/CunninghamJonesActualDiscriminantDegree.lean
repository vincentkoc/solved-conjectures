import CunninghamJonesDiscriminantTranslateSparsity
import CunninghamJonesAnchoredDiscriminantRank
import CunninghamJonesNegativeDiscriminantSigns
import CunninghamJonesPoweredDensity

/-! Density-one discriminant independence forces a power-of-two divisor in the
splitting degree of the original bank of Jones polynomials. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial Finset Filter
open scoped Classical
noncomputable section

def rationalJones (n t k : ℕ) := (jonesSumPolynomial (jonesConstant (t+2*k)) n).map (Int.castRingHom ℚ)

theorem rational_shape {n : ℕ} (hn : 1<n) (t k : ℕ) :
    (rationalJones n t k).Monic ∧ (rationalJones n t k).natDegree=n ∧
    (rationalJones n t k).discr=(actualDisc n t k:ℚ) := by
  let f := jonesSumPolynomial (jonesConstant (t+2*k)) n
  have m : f.Monic := (jonesSumPolynomial_shape _ n).2 (by omega)
  have d : f.natDegree=n := (jonesSumPolynomial_shape _ n).1
  exact ⟨m.map _,(m.natDegree_map _).trans d,monic_discr_map m (d.trans_gt (by omega)) _⟩

def fullDiscriminantDegree (n t : ℕ) (A : Finset ℕ) : Prop :=
  Module.finrank ℚ (∏ k ∈ A,resolver (actualDisc n t k:ℚ)).SplittingField=2^A.card ∧
    2^A.card ∣ Module.finrank ℚ (∏ k ∈ A,rationalJones n t k).SplittingField

theorem degree_of_no_relation {n t : ℕ} (hn : 1<n) {A : Finset ℕ}
    (ind : ∀ B⊆A, B.Nonempty → ¬IsSquare (∏ k ∈ B,actualDisc n t k)) :
    fullDiscriminantDegree n t A := by
  have shape := rational_shape hn t
  have eq (k : ℕ) := (shape k).2.2
  have converted (B : Finset ℕ) (sub : B⊆A) (ne : B.Nonempty) :
      ¬IsSquare (∏ k ∈ B,(actualDisc n t k:ℚ)) := by
    rw [←Int.cast_prod,Rat.isSquare_intCast_iff]
    exact ind B sub ne
  refine ⟨resolver_degree converted,divisor_of_independent_discriminants
    (fun k _ => (shape k).1) (fun k _ => (shape k).2.1.trans_gt (by omega)) ?_⟩
  simpa only [eq] using converted

theorem good_starts_density {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    (badStarts n A)ᶜ.HasDensity 1 := by
  apply density_one_of_exceptional_windows
  intro ε ep
  obtain ⟨L,cap⟩ := uniform_independent_discriminants hn A ep
  refine ⟨L,fun N hN a => ?_⟩
  have id : badStarts n A ∩ Set.Ico a (a+N)=(hits (badStarts n A) a N : Set ℕ) := by
    ext j
    simp [hits,and_comm]
  rw [id,Set.ncard_coe_finset]
  exact cap N hN a

theorem full_discriminant_degree_density {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    ∃ G : Set ℕ, G.HasDensity 1 ∧ ∀ j∈G, fullDiscriminantDegree n (2*j+1) A := by
  refine ⟨(badStarts n A)ᶜ,good_starts_density hn A,?_⟩
  intro j hj
  exact degree_of_no_relation hn (fun B sub ne sq => hj ⟨B,sub,ne,sq⟩)

theorem full_discriminant_degree_cofinite {n : ℕ} (hn : 1<n) (sign : n%4=2 ∨ n%4=3) (A : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop, Odd t → fullDiscriminantDegree n t A := by
  filter_upwards [full_at_negative_sign hn ((negative_sign_iff n).mpr sign) A] with t free
  exact fun odd => degree_of_no_relation hn (free odd)

theorem cofinite_joint_degree_divisor {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop, Odd t →
      2^(A.card-1) ∣ Module.finrank ℚ (∏ k ∈ A,rationalJones n t k).SplittingField := by
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨a,ha⟩ := ne
  filter_upwards [eventually_nonzero_actual hn a,even_subbanks hn A] with t nz free
  intro odd
  let E := (∏ k ∈ A,rationalJones n t k).SplittingField
  let d (k : ℕ) : ℚ := actualDisc n t k
  have sh := rational_shape hn t
  have branch (k : ℕ) (hk : k∈A) : IsSquare (algebraMap ℚ E (d k)) := by
    change IsSquare (algebraMap ℚ E (actualDisc n t k:ℚ))
    rw [←(sh k).2.2]
    exact discriminants_square_in_bank (fun k _ => (sh k).1) (fun k _ => (sh k).2.1.trans_gt (by omega)) k hk
  have ev (B : Finset ℕ) (sub : B⊆A) (ne : B.Nonempty) (e : Even B.card) :
      ¬IsSquare (∏ k∈B,d k) := by
    simp only [d,←Int.cast_prod,Rat.isSquare_intCast_iff]
    exact free odd B sub ne e
  have ind := anchor_independent (d:=d) ha (by dsimp [d];exact_mod_cast nz odd) ev
  have dvd := independent_squares_divide (A:=A.erase a) (d:=fun k => d a*d k) E ind
    (fun k hk => by rw [map_mul];exact (branch a ha).mul (branch k (mem_of_mem_erase hk)))
  simpa only [card_erase_of_mem ha] using dvd

#print axioms cofinite_joint_degree_divisor

#print axioms full_discriminant_degree_density
#print axioms full_discriminant_degree_cofinite
end
end CunninghamChain.JonesDiscriminantRank
