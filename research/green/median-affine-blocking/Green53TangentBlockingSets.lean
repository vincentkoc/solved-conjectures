import Green53ParallelBinaryFibres

/-! # The other slices at a tangent flat of a binary blocking set -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

def blocks {n : ℕ} (d : ℕ) (B : Finset (Cube n)) : Prop :=
  ∀ Q : Cube n →ₗ[F] Cube d,Function.Surjective Q → ∀ w : Cube d,∃ x∈B,Q x=w

def slice {n d : ℕ} (B : Finset (Cube n)) (Q : Cube n →ₗ[F] Cube d) (w : Cube d) :=
  B.filter fun x => Q x=w

theorem tangent_slice {n d : ℕ} {B : Finset (Cube n)} (hits : blocks d B)
    (Q : Cube n →ₗ[F] Cube d) (surj : Function.Surjective Q) (p : Cube n)
    (tangent : ∀ x∈B,Q x=Q p → x=p) {w : Cube d} (other : w≠Q p) :
    n-d+1≤(slice B Q w).card := by
  classical
  by_contra! small
  let k := w-Q p
  have kn : k≠0 := sub_ne_zero.mpr other
  have wq : Q p+k=w := by dsimp [k]; abel
  let U := ((slice B Q w).image fun x => x-p)
  let W := Submodule.span F (U : Set (Cube n))
  have rank := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at rank
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at rank
  have dim : Module.finrank F W≤Module.finrank F Q.ker := by
    have h := (finrank_span_finset_le_card (R:=F) U).trans (card_image_le (s:=slice B Q w) (f:=fun x => x-p))
    change Module.finrank F W≤_ at h
    omega
  obtain ⟨z,hz,zw⟩ := hits Q surj w
  have incl (x) (hx : x∈B) (eqn : Q x=w) : x-p∈W :=
    Submodule.subset_span (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,eqn⟩,rfl⟩)
  have off : ∃ v∈Q.ker,v∉W := by
    by_contra! all
    have eqn := Submodule.eq_of_le_of_finrank_le (show Q.ker≤W from all) dim
    have hv : z-p∈Q.ker := eqn ▸ incl z hz zw
    exact kn (by simpa [k,map_sub,zw] using LinearMap.mem_ker.mp hv)
  obtain ⟨v,hv,vout⟩ := off
  obtain ⟨l,vl,ann⟩ := Submodule.exists_le_ker_of_notMem vout
  have v1 : l v=1 := (show ∀ t:F,t≠0 → t=1 from by decide) _ vl
  obtain ⟨a,ak,_⟩ := Submodule.exists_le_ker_of_notMem (p:= (⊥:Submodule F (Cube d))) (v:=k) (by simpa using kn)
  have a1 : a k=1 := (show ∀ t:F,t≠0 → t=1 from by decide) _ ak
  let L := exchange Q k l a
  obtain ⟨x,hx,hit⟩ := hits L (exchange_surjective Q surj k l a v (LinearMap.mem_ker.mp hv) v1) (L p+k)
  have pair := exchange_other Q k l a hit
  have same : L x=L p := by
    rcases pair with h|h
    · rw [tangent x hx h]
    · have ann' := LinearMap.mem_ker.mp (ann (incl x hx (h.trans wq)))
      rw [map_sub,sub_eq_zero] at ann'
      exact exchange_pair Q k l a a1 h ann'
  exact kn (by rw [same] at hit; simpa using hit.symm)

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.blocks
#print axioms Green53MedianAffineBlocking.slice
#print axioms Green53MedianAffineBlocking.tangent_slice
