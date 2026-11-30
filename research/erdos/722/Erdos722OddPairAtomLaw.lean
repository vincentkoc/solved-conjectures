import Erdos722OddPairCouplingBudget
import Erdos722MarkedPermutationLaw

/-! Finite Poisson error for the disjoint right-translation collision count at odd block size. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv PoissonOverlap
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem regular_pair_coupling_error {r k : ℕ} (rank : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (large : 8*k≤Fintype.card G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2) (oriented : ∀ z∈P,z.swap∉P) :
    (Fintype.card G:ℝ)*markedCouplingError P (regularPairTargets G k)≤
      ((P.card*(regularPairTargets G k).card*(oddCouplingBudget k*(Fintype.card G).factorial):ℕ):ℝ) := by
  classical
  let T := regularPairTargets G k
  have amb (z : Finset G × Finset G) (hz : z∈P) : z∈ambientPairs G k :=
    mem_ambientPairs.mpr ⟨uniform _ (source z hz).1,uniform _ (source z hz).2,apart z hz⟩
  have num : Fintype.card G*(∑ s∈P,∑ t∈T,∑ g : Perm G,regularPairCost P k s t g)≤
      P.card*T.card*(oddCouplingBudget k*(Fintype.card G).factorial) := by
    rw [mul_sum]
    exact (sum_le_sum (fun s hs => regular_pair_cost_sum rank size D uniform thin large P source apart hs
      (oriented s hs))).trans_eq (by simp [T,mul_assoc])
  have bound : markedCouplingError P T≤∑ s∈P,∑ t∈T,∑ g : Perm G,(regularPairCost P k s t g:ℝ) := by
    apply sum_le_sum
    intro s hs
    apply sum_le_sum
    intro t ht
    have ta : t∈ambientPairs G k := (mem_filter.mp ht).1
    obtain ⟨a,_,_⟩ := mem_ambientPairs.mp ta
    have nz : (pairPoints t).Nonempty := (card_pos.mp (by omega : 0<t.1.card)).mono subset_union_left
    apply sum_le_sum
    intro g _
    exact split_marked_exposure P T hs ht (ordered_pair_shape (amb s hs) ta) nz g
  exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (Fintype.card G))).trans (by exact_mod_cast num)

theorem odd_marked_poisson_l1 {r k : ℕ} (rank : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (large : 8*k≤Fintype.card G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2) (oriented : ∀ z∈P,z.swap∉P)
    {rate : ℝ} (nn : 0≤rate) (small : rate<1) :
    let T := regularPairTargets G k
    let μ := markedMean P T k k 0
    (∑' j,|markedAtom P T j-poissonAtom rate j|)≤
      2*((2*(oddCouplingBudget k:ℝ)*μ/(Fintype.card G)+|μ-rate|)/(1-rate)) := by
  classical
  let T := regularPairTargets G k
  let v := Fintype.card G
  let K := pairOrbitCount v k k 0
  have pos : 0<v := Fintype.card_pos
  have kp : 0<K := by
    simp only [K,pairOrbitCount,Nat.choose_zero_right,one_mul,Nat.sub_zero]
    exact Nat.mul_pos (Nat.choose_pos (by dsimp [v];omega)) (Nat.choose_pos (by dsimp [v];omega))
  have shape (z : Finset G × Finset G) (hz : z∈ambientPairs G k) :
      z.1.card=k ∧ z.2.card=k ∧ (z.2∩z.1).card=0 := by
    obtain ⟨a,b,d⟩ := mem_ambientPairs.mp hz
    exact ⟨a,b,by rw [disjoint_iff_inter_eq_empty.mp d.symm,card_empty]⟩
  have cmp := marked_poisson_comparison (P:=P) (T:=T)
    (fun z h => shape z (mem_ambientPairs.mpr ⟨uniform _ (source z h).1,uniform _ (source z h).2,apart z h⟩))
    (fun z h => shape z (mem_filter.mp h).1) kp nn small
  apply cmp.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr small).le
  apply add_le_add_left
  have cost := regular_pair_coupling_error rank size D uniform thin large P source apart oriented
  have kr : (0:ℝ)<K := Nat.cast_pos.mpr kp
  have vr : (0:ℝ)<v := Nat.cast_pos.mpr pos
  have fr : (0:ℝ)<v.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Fintype.card_perm]
  change 2*markedCouplingError P T/((K:ℝ)*v.factorial)≤2*(oddCouplingBudget k:ℝ)*((P.card:ℝ)*T.card/K)/v
  apply (div_le_div_iff₀ (mul_pos kr fr) vr).mpr
  push_cast at cost
  change (v:ℝ)*markedCouplingError P T≤(P.card:ℝ)*T.card*((oddCouplingBudget k:ℝ)*v.factorial) at cost
  calc
    _≤2*((P.card:ℝ)*T.card*((oddCouplingBudget k:ℝ)*v.factorial)) := by linarith only [mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ)≤2)]
    _=_ := by field_simp

#print axioms regular_pair_coupling_error
#print axioms odd_marked_poisson_l1
end
end Erdos722.OddRegularPoisson
