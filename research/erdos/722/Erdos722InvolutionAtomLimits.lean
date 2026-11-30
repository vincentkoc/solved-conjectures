import Erdos722InvolutionCommonBlocks
import Erdos722InvolutionRateLimits

/-! The expected number of intersecting winners controls the difference
between the zero atom and the actual fraction of block-disjoint copies. -/
namespace Erdos722.PrescribedInvolution
open Finset Filter Topology Equiv OddRegularPoisson RegularPacking PoissonOverlap HigherRegularPacking
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem any_mark_probability (P T : Finset (Finset X×Finset X)) {a b i : ℕ}
    (src : ∀ z∈P,z.1.card=a ∧ z.2.card=b ∧ (z.2∩z.1).card=i)
    (dst : ∀ z∈T,z.1.card=a ∧ z.2.card=b ∧ (z.2∩z.1).card=i)
    (pos : 0<pairOrbitCount (Fintype.card X) a b i) :
    ((univ.filter fun g : Perm X => ∃ z∈P,pairRelabel g z∈T).card:ℝ)/Fintype.card (Perm X)≤markedMean P T a b i := by
  let E := univ.filter fun g : Perm X => ∃ z∈P,pairRelabel g z∈T
  let C := (pairOrbitCount (Fintype.card X) a b i:ℝ)
  let F := (Fintype.card (Perm X):ℝ)
  have cap : E.card≤∑ g : Perm X,markedCount P T g := by
    rw [card_filter]
    apply sum_le_sum
    intro g _
    split_ifs with hit
    · obtain ⟨z,hz,win⟩ := hit
      exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,win⟩⟩
    · exact Nat.zero_le _
  have h := marked_test_function src dst (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at h
  have hc : 0<C := Nat.cast_pos.mpr pos
  have hf : 0<F := Nat.cast_pos.mpr Fintype.card_pos
  change (E.card:ℝ)/F≤(P.card:ℝ)*T.card/C
  apply (div_le_div_iff₀ hf hc).mpr
  have realCap : (E.card:ℝ)≤∑ g : Perm X,(markedCount P T g:ℝ) := by exact_mod_cast cap
  have mul := mul_le_mul_of_nonneg_left realCap hc.le
  change (P.card:ℝ)*((T.card:ℝ)*F)=C*∑ g : Perm X,(markedCount P T g:ℝ) at h
  linarith only [mul,h]

def overlapError (v r k : ℕ) := ∑ i∈Ico 1 r,intersectingRate v r k i

theorem overlap_error_vanish (r : ℕ) : Tendsto (fun v => overlapError v r (2*r)) atTop (𝓝 0) := by
  have lim := tendsto_finsetSum (Ico 1 r) (f:=fun i v => intersectingRate v r (2*r) i)
    (fun i hi => intersecting_rate_vanish (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le)
  simpa only [overlapError,sum_const_zero] using lim

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem zero_packing_gap {r k : ℕ} (D : Finset (Finset G)) (pos : 0<k)
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (rk : r≤k)
    {s : G} (ord : orderOf s=2) (room : 2*k≤Fintype.card G) :
    |mixedAtom D s k 0-packingFraction D (Equiv.mulRight s)|≤overlapError (Fintype.card G) r k := by
  let v := Fintype.card G
  let F := (Fintype.card (Perm G):ℝ)
  let Z := univ.filter fun g : Perm G => markedCount (mixedSources D) (mixedTargets s k) g=0
  let W := univ.filter fun g : Perm G => avoids D (Equiv.mulRight s) g
  let V := fun i => univ.filter fun g : Perm G => ∃ z∈rankPairs D i,pairRelabel g z∈overlapTargets s k i
  let I := Ico 1 r
  have fp : 0<F := Nat.cast_pos.mpr Fintype.card_pos
  have sub : W⊆Z := by
    intro g hg
    exact mem_filter.mpr ⟨mem_univ _,avoids_no_winner pos uniform s g (mem_filter.mp hg).2⟩
  have cap : Z⊆W∪I.biUnion V := by
    intro g hg
    by_cases good : avoids D (Equiv.mulRight s) g
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,good⟩)
    · obtain ⟨i,hi,z,hz,hit⟩ := no_winner_obstruction pos uniform thin ord g (mem_filter.mp hg).2 good
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,z,hz,hit⟩⟩)
  have count : Z.card≤W.card+∑ i∈I,(V i).card := ((card_le_card cap).trans (card_union_le ..)).trans
    (Nat.add_le_add_left (card_biUnion_le ..) _)
  have atom : mixedAtom D s k 0=(Z.card:ℝ)/F := by
    simp only [mixedAtom,markedAtom,histogram,Z,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,F]
  rw [atom]
  change |(Z.card:ℝ)/F-W.card/F|≤_
  rw [←sub_div,abs_div,abs_of_pos fp,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast card_le_card sub))]
  have c : (Z.card:ℝ)≤W.card+∑ i∈I,((V i).card:ℝ) := by exact_mod_cast count
  calc
    _≤(∑ i∈I,((V i).card:ℝ))/F := div_le_div_of_nonneg_right (by linarith only [c]) fp.le
    _ = ∑ i∈I,((V i).card:ℝ)/F := sum_div ..
    _≤_ := by
      apply sum_le_sum
      intro i hi
      have ir : i≤r := (mem_Ico.mp hi).2.le
      have shapeS (z : Finset G×Finset G) (hz : z∈rankPairs D i) : z.1.card=k ∧ z.2.card=k ∧ (z.2∩z.1).card=i := by
        obtain ⟨m,inc⟩ := mem_filter.mp hz
        obtain ⟨a,b⟩ := mem_product.mp m
        exact ⟨uniform _ a,uniform _ b,inc⟩
      have shapeT (z : Finset G×Finset G) (hz : z∈overlapTargets s k i) : z.1.card=k ∧ z.2.card=k ∧ (z.2∩z.1).card=i := by
        obtain ⟨a,e,inc⟩ := (mem_filter.mp hz).2
        exact ⟨a,by rw [e,rightImage,card_map,a],(congrArg card (inter_comm ..)).trans inc⟩
      have cp : 0<pairOrbitCount v k k i := Nat.mul_pos (Nat.choose_pos (by dsimp [v];omega))
        (Nat.mul_pos (Nat.choose_pos (ir.trans rk)) (Nat.choose_pos (by dsimp [v];omega)))
      exact (any_mark_probability _ _ shapeS shapeT cp).trans (overlap_mean_bound D uniform thin ir rk ord room)

#print axioms any_mark_probability
#print axioms overlapError
#print axioms overlap_error_vanish
#print axioms zero_packing_gap
end
end Erdos722.PrescribedInvolution
