import Erdos722InvolutionSourceContacts

/-! Even if a candidate is completely contained in a prescribed small support,
its unconditioned probability is at most a constant divided by the order. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv RegularPacking OddRegularPoisson CyclicPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem individual_frequency {r : ℕ} (rank : 0<r) (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=2*r)
    {s : G} (ord : orderOf s=2) (room : 4*(2*r)≤Fintype.card G) {z : Finset G×Finset G}
    (src : z∈mixedSources D) :
    Fintype.card G*(univ.filter (fun h : Perm G => pairRelabel h z∈mixedTargets s (2*r))).card≤
      ((2*r).factorial*2^(2*(2*r)))*(Fintype.card G).factorial := by
  let k := 2*r
  let v := Fintype.card G
  let V := univ.filter (fun h : Perm G => pairRelabel h z∈mixedTargets s k)
  have vp : 0<v := Fintype.card_pos
  have pi : V⊆pinnedFibre ∅ (1:Perm G) := by simp [pinnedFibre]
  have fc : (pinnedFibre ∅ (1:Perm G)).card=v.factorial := by simp only [pinned_fibre_card,card_empty,Nat.sub_zero,v]
  rcases mem_union.mp src with only|pair
  · obtain ⟨A,ha,eq⟩ := mem_map.mp only
    have h := single_exposure_scaled (U:=∅) (δ:=0) (uniform A ha) (Or.inl rfl)
      (by simp only [card_empty,zero_add];omega) ord 1 V pi (fun h hh => by
        have hit := (mem_filter.mp hh).2
        change pairRelabel h z∈mixedTargets s k at hit
        rwa [←eq,relabel_single,single_wins (by dsimp [k];omega)] at hit)
    simp only [inter_empty,card_empty,Nat.sub_zero,add_zero,fc,uniform A ha] at h
    change v*V.card≤_
    have pow : v≤v^r := by simpa only [pow_one] using Nat.pow_le_pow_right vp rank
    exact ((Nat.mul_le_mul_right _ pow).trans h).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  · obtain ⟨⟨a,b⟩,apart,_⟩ := oriented_source_data D pair
    have sz := uniform _ a
    have same := sz.trans (uniform _ b).symm
    have h := pair_exposure_scaled (U:=∅) (δ:=0) apart rank sz same (Or.inl rfl)
      (by simp only [card_empty,zero_add,sz];omega) s 1 V pi (fun h hh => by
        have hit := (mem_filter.mp hh).2
        change pairRelabel h z∈mixedTargets s k at hit
        have tgt := (pair_wins (by dsimp [k];omega : 0<k) (pairRelabel h z)
          (show (z.2.map h.toEmbedding).card=k by rw [card_map,uniform _ b])).mp hit
        exact (mem_shift_targets.mp tgt).2.2.symm)
    simp only [inter_empty,card_empty,Nat.sub_zero,add_zero,fc,sz] at h
    have pow : v≤v^(r+r) := by
      simpa only [pow_one] using Nat.pow_le_pow_right vp (show 1≤r+r by omega)
    exact (Nat.mul_le_mul_right _ pow).trans h

def containedMarks (P : Finset (Finset G×Finset G)) (U : Finset G) := P.filter fun z => pairPoints z⊆U

omit [Group G] [Fintype G] in
theorem contained_mark_bound (P : Finset (Finset G×Finset G)) (U : Finset G) :
    (containedMarks P U).card≤(2^U.card)^2 := by
  have sub : containedMarks P U⊆U.powerset ×ˢ U.powerset := by
    intro z hz
    have both := (mem_filter.mp hz).2
    exact mem_product.mpr ⟨mem_powerset.mpr (subset_union_left.trans both),
      mem_powerset.mpr (subset_union_right.trans both)⟩
  exact (card_le_card sub).trans_eq (by simp [pow_two])

theorem unconditioned_small_family {r : ℕ} (rank : 0<r) (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=2*r)
    {s : G} (ord : orderOf s=2) (room : 4*(2*r)≤Fintype.card G)
    (P : Finset (Finset G×Finset G)) (sub : P⊆mixedSources D) :
    Fintype.card G*(∑ h : Perm G,markedCount P (mixedTargets s (2*r)) h)≤
      P.card*(((2*r).factorial*2^(2*(2*r)))*(Fintype.card G).factorial) := by
  have eq : (∑ h : Perm G,markedCount P (mixedTargets s (2*r)) h)=
      ∑ z∈P,(univ.filter (fun h : Perm G => pairRelabel h z∈mixedTargets s (2*r))).card := by
    simp only [markedCount,markedWinners,card_filter]
    exact sum_comm
  rw [eq,mul_sum]
  exact (sum_le_sum (fun z hz => individual_frequency rank D uniform ord room (sub hz))).trans_eq (by simp)

#print axioms individual_frequency
#print axioms containedMarks
#print axioms contained_mark_bound
#print axioms unconditioned_small_family
end
end Erdos722.PrescribedInvolution
