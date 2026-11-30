import Green51BalancedSidonPartitions

/-! # Enumerating the affine targets inside a given binary double -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51SidonThinning
open scoped Classical
local notation "F" => ZMod 2
noncomputable local instance (k n : ℕ) : Fintype (Cube k →ₗ[F] Cube n) :=
  Fintype.ofInjective (fun L : Cube k →ₗ[F] Cube n => (L : Cube k → Cube n)) DFunLike.coe_injective

noncomputable def image_flat {k n : ℕ} (p : Cube n × (Cube k →ₗ[F] Cube n)) : Finset (Cube n) :=
  univ.image fun u => p.1+p.2 u

noncomputable def targets {n : ℕ} (k : ℕ) (D : Finset (Cube n)) : Finset (Finset (Cube n)) :=
  (univ.image (@image_flat k n)).filter fun U => U.card=2^k ∧ U⊆D

theorem target_count {n : ℕ} (k : ℕ) (D : Finset (Cube n)) : (targets k D).card≤2^(n*(k+1)) := by
  classical
  have lincard : Fintype.card (Cube k →ₗ[F] Cube n)=2^(k*n) := by
    rw [Module.card_eq_pow_finrank (K:=F),Module.finrank_linearMap]
    simp [Cube]
  have cap : (targets k D).card ≤ Fintype.card (Cube n × (Cube k →ₗ[F] Cube n)) :=
    (card_filter_le ..).trans (card_image_le.trans (by simp))
  rw [Fintype.card_prod,lincard] at cap
  simpa [Cube,Fintype.card_pi,Nat.mul_add,pow_add,Nat.mul_comm,Nat.add_comm] using cap

theorem target_inside {n k : ℕ} {D U : Finset (Cube n)} (h : U∈targets k D) : U.card=2^k ∧ U⊆D :=
  (mem_filter.mp h).2

theorem witness_target {n k : ℕ} {D E : Finset (Cube n)} (sub : E⊆D)
    (W : Submodule F (Cube n)) (x : Cube n) (dim : k≤finrank F W)
    (inside : x +ᵥ (W:Set (Cube n)) ⊆ (↑E:Set _)) :
    ∃ U∈targets k D,U⊆E := by
  classical
  have room : finrank F (Cube k)≤finrank F W := by simpa [Cube] using dim
  obtain ⟨L,inj⟩ := (finrank_le_iff_exists_linearMap (R:=F)).mp room
  let p := (x,W.subtype.comp L)
  have inE : image_flat p⊆E := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact inside ⟨(L u).val,(L u).property,rfl⟩
  have card : (image_flat p).card=2^k := by
    unfold image_flat
    rw [card_image_of_injective _]
    · simp [Cube,Fintype.card_pi]
    · intro u v eq
      exact inj (Subtype.ext (add_left_cancel eq))
  exact ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_univ _,rfl⟩,card,inE.trans sub⟩,inE⟩

end Green51SidonThinning

#print axioms Green51SidonThinning.image_flat
#print axioms Green51SidonThinning.targets
#print axioms Green51SidonThinning.target_count
#print axioms Green51SidonThinning.target_inside
#print axioms Green51SidonThinning.witness_target
