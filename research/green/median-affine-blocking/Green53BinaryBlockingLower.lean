import Green53TangentBlockingSets

/-! # The affine blocking-set bound in the binary cube -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

theorem coordinate_projection {n d : ℕ} (len : d≤n) :
    ∃ Q : Cube n →ₗ[F] Cube d, Function.Surjective Q := by
  let Q : Cube n →ₗ[F] Cube d := LinearMap.pi fun j => LinearMap.proj (Fin.castLE len j)
  refine ⟨Q,?_⟩
  intro y
  refine ⟨fun j => if hj : j.val<d then y ⟨j.val,hj⟩ else 0,?_⟩
  funext j
  change (if hj : j.val<d then y ⟨j.val,hj⟩ else 0)=y j
  simp [j.isLt]

theorem binary_blocking_lower {n d : ℕ} (le : d≤n) (B : Finset (Cube n)) (hit : blocks d B) :
    (2^d-1)*(n-d+1)+1≤B.card := by
  classical
  let family := B.powerset.filter (blocks d)
  obtain ⟨S,hS,minS⟩ := exists_min_image family Finset.card
    (show family.Nonempty from ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hit⟩⟩)
  obtain ⟨sB,hits⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp sB
  obtain ⟨Q0,q0⟩ := coordinate_projection le
  obtain ⟨p,hp,_⟩ := hits Q0 q0 0
  have non : ¬blocks d (S.erase p) := by
    intro yes
    have cand : S.erase p∈family := mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),yes⟩
    exact (not_lt_of_ge (minS _ cand)) (card_erase_lt_of_mem hp)
  unfold blocks at non
  push_neg at non
  obtain ⟨Q,surj,w,missing⟩ := non
  have unique (z) (hz : z∈S) (eqn : Q z=w) : z=p := by
    by_contra ne
    exact missing z (mem_erase.mpr ⟨ne,hz⟩) eqn
  obtain ⟨z,hz,hw⟩ := hits Q surj w
  have atp : Q p=w := unique z hz hw ▸ hw
  let U := (univ : Finset (Cube d)).erase w
  have each : ∀ j∈U,n-d+1≤(slice S Q j).card := by
    intro j hj
    exact tangent_slice hits Q surj p (fun x hx eqn => unique x hx (eqn.trans atp))
      (by simpa [atp,U] using (mem_erase.mp hj).1)
  have total := sum_le_sum each
  have count : ∑ j : Cube d,(slice S Q j).card=S.card := by
    simpa [slice] using sum_card_fiberwise_eq_card_filter S univ Q
  have sum := sum_erase_add (s:=(univ : Finset (Cube d))) (fun j => (slice S Q j).card) (mem_univ w)
  have positive : 0<(slice S Q w).card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,atp⟩⟩
  have size : U.card=2^d-1 := by simp [U,Fintype.card_pi,Fintype.card_fin,ZMod.card]
  have lower : (2^d-1)*(n-d+1)≤∑ j∈U,(slice S Q j).card := by simpa [size] using total
  change (∑ j∈U,(slice S Q j).card)+_= _ at sum
  exact (by omega : (2^d-1)*(n-d+1)+1≤S.card).trans (card_le_card sub)

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.coordinate_projection
#print axioms Green53MedianAffineBlocking.binary_blocking_lower
