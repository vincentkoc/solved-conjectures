import Erdos478SimultaneousRootSigns
import Erdos478FiniteScheduleCertificates
import Erdos478LargeGapSymmetricActions
import Erdos478CertifiedAlternatingGaps
import Erdos478PerfectRootKernels

/-! Prescribed permutations of all fourteen lists of roots. -/

namespace Erdos478.DiscriminantCharacters
open Polynomial Equiv Function Finset MulAction FrobeniusCounts BinaryGap FirstCollision PoissonGaps
open scoped Classical
noncomputable section

variable (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

abbrev coordinates (i : Fin 14) := toPermHom (Aut K) (GapRoots K (lengthAt i))

def jointAction : Aut K →* ((i : Fin 14) → Perm (GapRoots K (lengthAt i))) :=
  MonoidHom.pi (coordinates K)

def signVector : Aut K →* (Fin 14 → ℤˣ) := MonoidHom.pi fun i ↦ gapSign K (lengthAt i)

omit [FiniteDimensional ℚ K] in
private theorem prescribed_step (split : ∀ i : Fin 14, ((rationalGap (lengthAt i)).map (algebraMap ℚ K)).Splits)
    (full : ∀ i, fullGapAction (lengthAt i)) (i : Fin 14) (τ : Perm (GapRoots K (lengthAt i)))
    (even : Equiv.Perm.sign τ = 1) :
    ∃ h : Aut K, coordinates K i h = τ ∧ (∀ j < i, coordinates K j h = 1) ∧ signVector K h = 1 := by
  let S := (Iio i).image lengthAt
  have small (k : ℕ) (hk : k ∈ S) : 0 < k ∧ k < lengthAt i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact ⟨(length_conditions j).1.pos,degrees_increasing (mem_Iio.mp hj)⟩
  have sp (k : ℕ) (hk : k ∈ insert (lengthAt i) S) :
      ((rationalGap k).map (algebraMap ℚ K)).Splits := by
    rcases mem_insert.mp hk with rfl|h
    · exact split _
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact split _
  have large := alternating_lower_gaps K S (length_conditions i).1
    (by have := (length_conditions i).2.1; omega) (full i) small sp
  have member := JointPoisson.alternating_image_kernel (LowerKernel K S) (coordinates K i) (signVector K)
    (by rw [Nat.card_eq_fintype_card,gap_card K (length_conditions i).1 (split i)]
        have := (length_conditions i).2.1; omega) large (Equiv.Perm.mem_alternatingGroup.mpr even)
  obtain ⟨h,hh,hτ⟩ := member
  refine ⟨h,hτ,?_,hh.2⟩
  intro j hj
  have hk : lengthAt j ∈ S := mem_image_of_mem _ (mem_Iio.mpr hj)
  exact congrFun (show lowerAction K S h = 1 from hh.1) ⟨_,hk⟩

/-- The listed alternating kernels permit independent corrections that preserve
every sign, so simultaneous signs suffice to prescribe every permutation. -/
theorem joint_surjective_of_full
    (split : ∀ i : Fin 14, ((rationalGap (lengthAt i)).map (algebraMap ℚ K)).Splits)
    (full : ∀ i, fullGapAction (lengthAt i)) : Surjective (jointAction K) := by
  intro target
  obtain ⟨g₀,h₀⟩ := simultaneous_signs K split (fun i ↦ Equiv.Perm.sign (target i))
  let P (n : ℕ) := ∃ g : Aut K,
    (∀ i : Fin 14, i.val < n → coordinates K i g = target i) ∧
    ∀ i, gapSign K (lengthAt i) g = Equiv.Perm.sign (target i)
  have lift (n : ℕ) : P n := by
    induction n with
    | zero => exact ⟨g₀,by simp,h₀⟩
    | succ n ih =>
      obtain ⟨g,matched,signs⟩ := ih
      by_cases hi : n < 14
      · let i : Fin 14 := ⟨n,hi⟩
        let τ := target i*(coordinates K i g)⁻¹
        have ht : Equiv.Perm.sign τ = 1 := by
          change Equiv.Perm.sign (target i*(coordinates K i g)⁻¹) = 1
          rw [map_mul,map_inv,←signs i]
          exact mul_inv_cancel _
        obtain ⟨h,hh,lower,stable⟩ := prescribed_step K split full i τ ht
        refine ⟨h*g,?_,?_⟩
        · intro j hj
          rw [map_mul]
          by_cases he : j = i
          · subst j
            rw [hh]
            exact inv_mul_cancel_right _ _
          · have low : j < i := by change j.val < n; have : j.val ≠ n := fun h ↦ he (Fin.ext h); omega
            rw [lower j low,one_mul,matched j low]
        · intro j
          rw [map_mul,show gapSign K (lengthAt j) h = 1 from congrFun stable j,one_mul,signs]
      · exact ⟨g,fun j _ ↦ matched j (lt_of_lt_of_le j.isLt (by omega)),signs⟩
  obtain ⟨g,hg,_⟩ := lift 14
  exact ⟨g,funext fun i ↦ hg i i.isLt⟩

/-- Every tuple of permutations of the fourteen actual root sets is attained in
any finite normal splitting extension over the rationals. -/
theorem joint_surjective
    (split : ∀ i : Fin 14, ((rationalGap (lengthAt i)).map (algebraMap ℚ K)).Splits) :
    Surjective (jointAction K) := by
  apply joint_surjective_of_full K split
  intro i
  obtain ⟨prime,lo,hi⟩ := length_conditions i
  exact FrobeniusCertificates.full_of_certificate prime (FrobeniusCertificates.certified_interval prime lo hi)

#print axioms joint_surjective
#print axioms joint_surjective_of_full
end
end Erdos478.DiscriminantCharacters
