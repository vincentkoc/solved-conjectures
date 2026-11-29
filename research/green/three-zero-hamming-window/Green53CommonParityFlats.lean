import Green53TupleParityAverages
import Green53AffineBlockingDimension

/-! # Finding a large affine subspace after deleting a sparse section -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53ExactMedianCaps Green53MedianAffineBlocking
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

theorem section_flat {n : ℕ} (H : Submodule F (Cube n)) (B : Finset (Cube n))
    (small : (B.filter fun y => y∈H).card≤Module.finrank F H) :
    Module.finrank F H-1≤ maxCosetDim F (Cube n) (B:Set (Cube n))ᶜ := by
  classical
  let m := Module.finrank F H
  by_cases pos : 0< m
  · let e : Cube m ≃ₗ[F] H := LinearEquiv.ofFinrankEq _ _ (by simp [m])
    let f := H.subtype.comp e.toLinearMap
    have inj : Function.Injective f := Subtype.val_injective.comp e.injective
    let O := univ.filter fun x : Cube m => f x∈B
    have le : O.card≤(B.filter fun y => y∈H).card := by
      apply card_le_card_of_injOn f _ inj.injOn
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,(e x).property⟩
    have miss : ¬blocks 1 O := by
      intro hits
      have budget := binary_blocking_lower pos O hits
      norm_num at budget
      change (B.filter fun y => y∈H).card≤ m at small
      omega
    obtain ⟨S,_,rk,away⟩ := flat_from_missing miss
    apply (show m-1≤Module.finrank F (S.map f.toAffineMap).direction by
      rw [AffineSubspace.map_direction]
      change m-1≤Module.finrank F (S.direction.map f)
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f inj S.direction).symm]
      exact Nat.sub_le_of_le_add (by simpa only [Nat.add_comm] using rk.ge)).trans
    apply le_csSup
    · exact ⟨n,by rintro _ ⟨V,_,rfl⟩; simpa using Submodule.finrank_le V.direction⟩
    · refine ⟨S.map f.toAffineMap,?_,rfl⟩
      rintro _ ⟨x,hx,rfl⟩ hb
      exact away x hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  · change m-1≤_
    omega

theorem parity_flat {K n R : ℕ} (b : Fin K→Frame n) (good : exact_caps b)
    (odd : n%2=1) (rad : 2*(R+1)≤n+3) (admitted : R≤n/2+n/cap_scale K)
    (few : ∑ i,(survivors b i).card≤n-K)
    (c : Fin K→Cube n) (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) :
    n-(K+1)≤ maxCosetDim F (Cube n) (erased_uncovered b c R T+erased_uncovered b c R T) := by
  classical
  let Q := chart_parities b
  let B := omitted b c R T
  let S (i : Fin K) := (survivors b i).image fun j => (b i).symm (1+unit_word j)
  have sub : (B.filter fun y => y∈Q.ker) ⊆ univ.biUnion S := by
    intro y hy
    obtain ⟨ho,hker⟩ := mem_filter.mp hy
    have no := (mem_filter.mp ho).2
    have bad := mt (exact_sumset good c R admitted T small y).mpr no
    push_neg at bad
    obtain ⟨i,short⟩ := bad
    have ev : parity_form n (b i y)=0 := congrFun (LinearMap.mem_ker.mp hker) i
    obtain ⟨j,eqn⟩ := even_cap odd ev (by omega)
    have back : (b i).symm (1+unit_word j)=y := by rw [←eqn,LinearEquiv.symm_apply_apply]
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,back ▸ LinearMap.mem_ker.mp hker⟩,back⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun i _ => card_image_le (s:=survivors b i) (f:=fun j => (b i).symm (1+unit_word j)))))
  have dim := Q.finrank_range_add_finrank_ker
  have maxrank : Module.finrank F Q.range≤K := by simpa using Submodule.finrank_le Q.range
  rw [show Module.finrank F (Cube n)=n by simp] at dim
  have lower : n-K≤Module.finrank F Q.ker := by omega
  rw [←omitted_complement]
  exact (show n-(K+1)≤Module.finrank F Q.ker-1 by omega).trans
    (section_flat Q.ker B (bound.trans (few.trans lower)))

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.section_flat
#print axioms Green53ThreeZeroHammingWindow.parity_flat
