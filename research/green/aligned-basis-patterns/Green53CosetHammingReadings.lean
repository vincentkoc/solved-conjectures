import Green53SyndromeHammingBalance

/-! # Hamming readings from bases agreeing on a common subspace -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

theorem perm_distance (π : Equiv.Perm J) (x c : J → F) :
    hammingDist (fun j => x (π j)) c = hammingDist x (fun j => c (π.symm j)) := by
  classical
  unfold hammingDist
  apply card_bij (fun j _ => π j)
  · intro j h
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [Equiv.symm_apply_apply] using (mem_filter.mp h).2⟩
  · intro j _ k _ eq
    exact π.injective eq
  · intro k hk
    refine ⟨π.symm k,mem_filter.mpr ⟨mem_univ _,?_⟩,π.apply_symm_apply _⟩
    simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hk).2

theorem translated_distance (x v c : J → F) :
    hammingDist (x+v) c = hammingDist x (c-v) := by
  classical
  unfold hammingDist
  congr 1
  ext j
  simp [eq_sub_iff_add_eq]

/-- On every coset the given linear maps read the same word through coordinate
permutations and translations. All translated copies of a test pattern may be
included among the rows. -/
theorem aligned_readings {I P : Type*} (W : Submodule F (J → F))
    (b : I → (J → F) →ₗ[F] (J → F)) (π : I → Equiv.Perm J)
    (agree : ∀ i h, h∈W → ∀ j, b i h j = h (π i j))
    (c : I → J → F) (p : P → J → F) :
    ∃ a : ((J → F) ⧸ W) → I × P → J → F, ∀ x i v,
      hammingDist (b i (x+p v)) (c i) = hammingDist x (a (W.mkQ x) (i,v)) := by
  classical
  let z (w : (J → F) ⧸ W) := (W.mkQ_surjective w).choose
  have hz (w : (J → F) ⧸ W) : W.mkQ (z w)=w := (W.mkQ_surjective w).choose_spec
  let shift (w : (J → F) ⧸ W) (i : I) (v : P) (j : J) :=
    b i (z w) j - z w (π i j) + b i (p v) j
  refine ⟨fun w iv j => (c iv.1-shift w iv.1 iv.2) ((π iv.1).symm j),?_⟩
  intro x i v
  let w := W.mkQ x
  have ker : x-z w∈W := by
    rw [←Submodule.ker_mkQ W, LinearMap.mem_ker,map_sub,hz,sub_self]
  have eq : b i (x+p v)=(fun j => x (π i j)) + shift w i v := by
    funext j
    have cut := agree i _ ker j
    rw [map_sub] at cut
    simp only [Pi.sub_apply] at cut
    rw [map_add]
    change b i x j + b i (p v) j = x (π i j)+(b i (z w) j-z w (π i j)+b i (p v) j)
    rw [←sub_add_cancel (b i x j) (b i (z w) j),cut]
    abel
  rw [eq,translated_distance,perm_distance]
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.perm_distance
#print axioms Green53AlignedBallPatterns.translated_distance
#print axioms Green53AlignedBallPatterns.aligned_readings
