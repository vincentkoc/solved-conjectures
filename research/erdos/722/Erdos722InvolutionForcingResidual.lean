import Erdos722InvolutionForcingBudget
import Erdos722OddPairMeanApproximation

/-! Normalize each type of forced mark by its own orbit size. The error is
proportional to its contribution to the mean. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson RegularPacking PoissonOverlap
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Group G] in
theorem orbit_member_shape {a b : ℕ} {z : Finset G×Finset G} (h : z∈disjointOrbit G a b) :
    z.1.card=a ∧ z.2.card=b ∧ (z.2∩z.1).card=0 := by
  obtain ⟨l,r,d⟩ := mem_disjoint_orbit.mp h
  exact ⟨l,r,by rw [disjoint_iff_inter_eq_empty.mp d.symm,card_empty]⟩

theorem orbit_positive {v a b : ℕ} (fits : a+b≤v) : 0<pairOrbitCount v a b 0 := by
  simp only [pairOrbitCount,Nat.choose_zero_right,one_mul,Nat.sub_zero]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem single_shape_residual {r b : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    {s : G} (ord : orderOf s=2) (large : 8*(2*r)≤Fintype.card G) (bk : b≤2*r)
    (S R : Finset (Finset G×Finset G)) (src : S⊆mixedSources D) (ss : S⊆disjointOrbit G (2*r) b)
    (dst : R⊆mixedTargets s (2*r)) (ds : R⊆disjointOrbit G (2*r) b)
    (hom : ∀ U,Fintype.card G*(markedContacts R pairPoints U).card≤U.card*(R.card*(2*r+b))) (J : Finset ℕ) :
    let k := 2*r
    let N := markedCount (mixedSources D) (mixedTargets s k)
    let μ := markedMean S R k b 0
    ∑ j∈J,|weightedHit (markedCount S R) N (j+1)-μ*histogram N j|≤
      Fintype.card (Perm G)*(2*μ*((switchBudget k:ℝ)/Fintype.card G)) := by
  let k := 2*r
  let v := Fintype.card G
  let F := Fintype.card (Perm G)
  let C := pairOrbitCount v k b 0
  let P := mixedSources D
  let T := mixedTargets s k
  let N := markedCount P T
  let μ := markedMean S R k b 0
  let B := switchBudget k
  let force := fun a t : Finset G×Finset G => forceMarked a.1 a.2 t.1 t.2
  have cp : 0<(C:ℝ) := Nat.cast_pos.mpr (orbit_positive (by dsimp [v,k];omega))
  have vp : 0<(v:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have charge : v*(∑ a∈S,∑ t∈R,∑ g : Perm G,switchCharge P T a t g)≤S.card*(R.card*(B*v.factorial)) := by
    rw [mul_sum]
    exact (sum_le_sum (fun a ha => switch_charge_sum rank D uniform thin ord large bk
      (src ha) (ss ha) R dst ds hom)).trans_eq (by simp [B,k,v])
  have ma : forcingCost S R force N≤((∑ a∈S,∑ t∈R,∑ g : Perm G,switchCharge P T a t g:ℕ):ℝ) := by
    simp only [Nat.cast_sum,forcingCost]
    refine sum_le_sum fun a ha => sum_le_sum fun t ht => sum_le_sum fun g _ => ?_
    have nz : (pairPoints t).Nonempty := by
      have sz := (mem_disjoint_orbit.mp (ds ht)).1
      exact (card_pos.mp (sz.symm ▸ (by dsimp [k];omega : 0<k))).mono subset_union_left
    exact split_marked_exposure P T (src ha) (dst ht) (disjoint_orbit_shape (ss ha) (ds ht)) nz g
  have bound : (v:ℝ)*forcingCost S R force N≤(S.card:ℝ)*(R.card*(B*(F:ℝ))) := by
    refine (mul_le_mul_of_nonneg_left ma vp.le).trans ?_
    dsimp only [F]
    rw [Fintype.card_perm]
    exact_mod_cast charge
  have test := shape_residual_bound S R force (markedCount S R) N cp
    (marked_test_function (fun a ha => orbit_member_shape (ss ha)) (fun t ht => orbit_member_shape (ds ht))) J
  refine test.trans ?_
  change 2*forcingCost S R force N/(C:ℝ)≤F*(2*((S.card:ℝ)*R.card/C)*((B:ℝ)/v))
  field_simp
  nlinarith only [bound]

#print axioms orbit_member_shape
#print axioms orbit_positive
#print axioms single_shape_residual
end
end Erdos722.PrescribedInvolution
