import Green68BoundedCurveIntersections

/-! Finite lower bound for the number of points missed by a plane curve. -/
namespace Green68SeparatedDegreeProfile
open Finset MvPolynomial Green68MonicGraphFactors Green68SeparatedSecantGraphs
open Green68ShearedParabolaChords Green68BoundedCurveIntersections Green68SlopeIntervalSeparation

theorem shear_injective {p M s i j : ℕ} (pos : 0 < M) (budget : 2*M*s < p)
    (hi : i < s) (hj : j < s) (h : ((2*M*i:ℕ):ZMod p) = ((2*M*j:ℕ):ZMod p)) : i=j := by
  have eqn := cast_injective budget (Nat.mul_le_mul_left _ hi.le) (Nat.mul_le_mul_left _ hj.le) h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*M) eqn

theorem point_injective {p M s i j x y : ℕ} [Fact p.Prime] (mp : M < p) (budget : 2*M*s < p)
    (hi : i < s) (hj : j < s) (hx : x∈Icc 1 M) (hy : y∈Icc 1 M)
    (h : point p M i x=point p M j y) : i=j ∧ x=y := by
  obtain ⟨x1,xM⟩ := mem_Icc.mp hx
  have xy := cast_injective mp xM (mem_Icc.mp hy).2 (show (x:ZMod p)=y from congrFun h 0)
  subst y
  have xn : (x:ZMod p) ≠ 0 := by
    intro zero
    have := cast_injective mp xM (Nat.zero_le _) (show (x:ZMod p)=(0:ℕ) from by simpa using zero)
    omega
  have eqn : ordinate ((2*M*i:ℕ):ZMod p) x=ordinate ((2*M*j:ℕ):ZMod p) x := congrFun h 1
  have mul := add_left_cancel (show (x:ZMod p)^2+((2*M*i:ℕ):ZMod p)*x =
    (x:ZMod p)^2+((2*M*j:ℕ):ZMod p)*x from eqn)
  exact ⟨shear_injective (by omega) budget hi hj (mul_right_cancel₀ xn mul),rfl⟩

theorem lower_bound {p M s : ℕ} [Fact p.Prime] (pos : 0 < M) (mp : M < p)
    (budget : 2*M*s < p) (F : Plane (ZMod p)) (nz : F ≠ 0) :
    (s-F.totalDegree/2)*(M-2*F.totalDegree) ≤ Green68.numOffCurve F (graph p M s) := by
  classical
  let u (i : ℕ) : ZMod p := (2*M*i:ℕ)
  let C := (range s).filter fun i => restrictTo (u i) F=0
  let D := range s \ C
  let V (i : ℕ) := Icc 1 M \ hits M i F
  have inj : Set.InjOn u (C : Set ℕ) := by
    intro i hi j hj eqn
    exact shear_injective pos budget (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) eqn
  have cost := degree_cost (C.image u) F nz (by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2)
  rw [card_image_of_injOn inj] at cost
  have dcard : D.card=s-C.card := by
    rw [show D=range s \ C from rfl,card_sdiff_of_subset (filter_subset _ _),card_range]
  have vcard (i : ℕ) (hi : i∈D) : M-2*F.totalDegree ≤ (V i).card := by
    have proper : restrictTo (u i) F ≠ 0 := fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    have small := hit_bound mp F proper
    change _ ≤ (Icc 1 M \ hits M i F).card
    rw [card_sdiff_of_subset (show hits M i F ⊆ Icc 1 M from filter_subset _ _),Nat.card_Icc]
    omega
  let W : Finset (Σ _ : ℕ, ℕ) := D.sigma V
  let f (w : Σ _ : ℕ, ℕ) := point p M w.1 w.2
  have cover : W.card ≤ Green68.numOffCurve F (graph p M s) := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,x⟩ h
      obtain ⟨hi,hx⟩ := mem_sigma.mp h
      obtain ⟨xi,miss⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,mem_image.mpr ⟨x,xi,rfl⟩⟩,
        fun eqn => miss (mem_filter.mpr ⟨xi,eqn⟩)⟩
    · rintro ⟨i,x⟩ h ⟨j,y⟩ h' eqn
      obtain ⟨hi,hx⟩ := mem_sigma.mp h
      obtain ⟨hj,hy⟩ := mem_sigma.mp h'
      obtain ⟨rfl,rfl⟩ := point_injective mp budget (mem_range.mp (mem_sdiff.mp hi).1)
        (mem_range.mp (mem_sdiff.mp hj).1) (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 eqn
      rfl
  apply le_trans _ cover
  calc (s-F.totalDegree/2)*(M-2*F.totalDegree)
      ≤ D.card*(M-2*F.totalDegree) := Nat.mul_le_mul_right _ (by omega)
    _ = ∑ _i ∈ D, (M-2*F.totalDegree) := by simp
    _ ≤ ∑ i ∈ D, (V i).card := sum_le_sum vcard
    _ = W.card := (card_sigma _ _).symm

#print axioms Green68SeparatedDegreeProfile.shear_injective
#print axioms Green68SeparatedDegreeProfile.point_injective
#print axioms Green68SeparatedDegreeProfile.lower_bound
end Green68SeparatedDegreeProfile
