import MargulisFinitePolynomialTests

/-! Local finiteness of absolute products makes each signed integral evaluation locally constant
when restricted to representatives of a fixed orbit. -/

open Matrix Set Finset Filter MvPolynomial
open scoped BigOperators MatrixGroups Topology

namespace Margulis.ProductMinimum

def signedValue {n : ℕ} (g : SL(n,ℝ)) (z : Fin n → ℤ) : ℝ :=
  ∏ i, (g.val *ᵥ castVec z) i

private theorem orbit_value {n : ℕ} {g b : SL(n,ℝ)}
    (hb : (QuotientGroup.mk b : SL(n,ℝ) ⧸ intLattice n) ∈
      MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ) (QuotientGroup.mk g))
    (z : Fin n → ℤ) (hz : z ≠ 0) : ∃ t : Fin n → ℤ, t ≠ 0 ∧ productValue g t = |signedValue b z| := by
  obtain ⟨d,hd⟩ := hb
  change (QuotientGroup.mk (d.val * g) : SL(n,ℝ) ⧸ intLattice n) = QuotientGroup.mk b at hd
  obtain ⟨t,ht,e⟩ := same_lattice_vector hd z hz
  refine ⟨t,ht,?_⟩
  change b.val *ᵥ castVec z = (d.val.val * g.val) *ᵥ castVec t at e
  rw [← mulVec_mulVec] at e
  simp only [signedValue,abs_prod,e,diagonal_preserves_product,productValue]

private theorem near_finite_range {X : Type*} [TopologicalSpace X] (h : X) (f : X → ℝ)
    (cf : Continuous f) (T : Set ℝ) (hf : T.Finite) :
    ∀ᶠ b in 𝓝 h, f b ∈ T → f b = f h := by
  have hc : IsClosed (T \ {f h}) := hf.sdiff.isClosed
  have mem : f h ∈ (T \ {f h})ᶜ := by simp
  have ev := cf.continuousAt (hc.isOpen_compl.mem_nhds mem)
  filter_upwards [ev] with b hb
  intro inT
  by_contra ne
  exact hb ⟨inT,ne⟩

theorem near_integral_evaluation {n : ℕ} (g h : SL(n,ℝ))
    (finite : ∀ B : ℝ, (boundedProducts g B).Finite) (z : Fin n → ℤ) :
    ∀ᶠ b in 𝓝 h, (QuotientGroup.mk b : SL(n,ℝ) ⧸ intLattice n) ∈
      MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ) (QuotientGroup.mk g) →
      signedValue b z = signedValue h z := by
  by_cases hz : z = 0
  · subst z
    have e : castVec (0 : Fin n → ℤ) = 0 := by funext i; simp [castVec]
    simp [signedValue,e]
  let f (b : SL(n,ℝ)) := signedValue b z
  have cf : Continuous f := by unfold f signedValue; fun_prop
  let B := |f h| + 1
  let S := boundedProducts g B
  have fs : S.Finite := finite B
  let T := S ∪ Neg.neg '' S
  have ft : T.Finite := fs.union (fs.image Neg.neg)
  have bd : ∀ᶠ b in 𝓝 h, |f b| < B := cf.abs.continuousAt.tendsto.eventually_lt_const (by dsimp [B]; linarith)
  filter_upwards [near_finite_range h f cf T ft,bd] with b he bound
  intro hb
  apply he
  obtain ⟨t,ht,eq⟩ := orbit_value hb z hz
  have inS : |f b| ∈ S := ⟨t,ht,eq,bound.le⟩
  by_cases pos : 0 ≤ f b
  · exact Or.inl ((abs_of_nonneg pos) ▸ inS)
  · exact Or.inr ⟨|f b|,inS,by simp [abs_of_neg (lt_of_not_ge pos)]⟩

#print axioms Margulis.ProductMinimum.near_integral_evaluation

end Margulis.ProductMinimum
