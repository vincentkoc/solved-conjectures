import Erdos722FixedPathSteinerCount
import Erdos722ExceptionalSymmetries
import Erdos722SymmetricClassLimit
import Erdos722HalfInvolutionCarrier

/-! # The full point group of a typical symmetric fixed-path Steiner system -/
namespace Erdos722.PathTransport
open Finset Filter Topology QuadCompletion QuadSwitch FourPoint
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- The remaining classes have trivial full point group. -/
def asymmetricClasses (q : ℕ) (hq : 2≤q) := fillingClasses (q+1) (by omega) \ symmetricClasses q hq

theorem symmetric_membership {q : ℕ} (hq : 2≤q) (a : AllFillings (q+1)) :
    fillingClass (q+1) (by omega) a∈symmetricClasses q hq ↔
      1<Nat.card (automorphisms (design (q+1) (by omega) a)) := by
  let hd : 3≤q+1 := by omega
  let M := pathArray (q+1) hd
  rw [point_group_motions hd]
  constructor
  · intro h
    obtain ⟨b,hb,eq⟩ := mem_image.mp h
    have pos : 0<(motions M b).card := (mem_filter.mp hb).2
    rw [motions_class hd eq] at pos
    omega
  · intro h
    apply mem_image_of_mem
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change 1<(motions M a).card+1 at h
    exact Nat.lt_of_succ_lt_succ h

theorem involution_membership {q : ℕ} (hq : 2≤q) (a : AllFillings (q+1)) :
    fillingClass (q+1) (by omega) a∈involutionClasses q hq ↔ HalfInvolution (design (q+1) (by omega) a) := by
  rw [half_involution_iff hq a]
  constructor
  · intro h
    obtain ⟨b,hb,eq⟩ := mem_image.mp h
    have good : SinglePlane q _ := (mem_filter.mp hb).2
    rwa [motions_class (by omega) eq] at good
  · intro h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem asymmetric_decomposition {q : ℕ} (hq : 2≤q) :
    (asymmetricClasses q hq).card+(symmetricClasses q hq).card=(fillingClasses (q+1) (by omega)).card := by
  have sub : symmetricClasses q hq⊆fillingClasses (q+1) (by omega) := by
    rintro C hc
    obtain ⟨a,_,rfl⟩ := mem_image.mp hc
    exact mem_image_of_mem _ (mem_univ a)
  unfold asymmetricClasses
  rw [card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]

theorem asymmetric_exact_complement {q : ℕ} (hq : 2≤q) :
    (asymmetricClasses q hq).card+(symmetricClasses q hq).card=classNumerator (q+1)/4^(2^(q+1)) :=
  (asymmetric_decomposition hq).trans (exact_path_systems (q+1) (by omega)).1

/-- At each base order at least 64, one of the canonical rank-prescribed
systems has an involution fixing half the points as its entire nonidentity point group. -/
theorem half_involution_exists {q : ℕ} (hq : 5≤q) :
    ∃ D : Finset (Finset (Fin (4*2^(q+1)))), D.IsBlockDesign 3 4 ∧
      (binaryIncidence D).rank=4*2^(q+1)-(q+2) ∧ HalfInvolution D := by
  have bounds := (normalized_symmetric_bounds hq).1
  have big : 1<(2:ℝ)^q := one_lt_pow₀ (by norm_num) (by omega)
  have low : 0<1-((2:ℝ)^q)⁻¹ := sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr big)
  have pos := low.trans_le bounds
  have non : (involutionClasses q (by omega)).Nonempty := by
    by_contra no
    have empty := not_nonempty_iff_eq_empty.mp no
    simp [empty,normalizedSymCount] at pos
  obtain ⟨c,hc⟩ := non
  obtain ⟨a,ha,eq⟩ := mem_image.mp hc
  have mem : fillingClass (q+1) (by omega) a∈involutionClasses q (by omega) := eq.symm ▸ hc
  have rank := design_rank (q+1) (by omega) a
  exact ⟨_,rank.1,by omega,(involution_membership (by omega) a).mp mem⟩

#print axioms asymmetricClasses
#print axioms symmetric_membership
#print axioms involution_membership
#print axioms asymmetric_decomposition
#print axioms asymmetric_exact_complement
#print axioms half_involution_exists
end
end Erdos722.PathTransport
