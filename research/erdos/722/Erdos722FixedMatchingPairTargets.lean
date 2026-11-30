import Erdos722OddTargetCensus

/-! For one nonidentity shift, each disjoint ordered target pair is determined by its first
block. The omitted first blocks each contain some pair of consecutive orbit points. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def separatedStarts (g : G) (k : ℕ) : Finset (Finset G) :=
  (univ.powersetCard k).filter fun A => Disjoint A (rightImage A g)

def shiftTargets (g : G) (k : ℕ) : Finset (Finset G×Finset G) :=
  (separatedStarts g k).map ⟨fun A => (A,rightImage A g),fun _ _ h => congrArg Prod.fst h⟩

theorem shift_target_card (g : G) (k : ℕ) : (shiftTargets g k).card=(separatedStarts g k).card :=
  card_map _

theorem mem_shift_targets {g : G} {k : ℕ} {z : Finset G×Finset G} :
    z∈shiftTargets g k ↔ z.1.card=k ∧ Disjoint z.1 z.2 ∧ z.2=rightImage z.1 g := by
  constructor
  · intro h
    obtain ⟨A,hA,rfl⟩ := mem_map.mp h
    obtain ⟨size,disj⟩ := mem_filter.mp hA
    exact ⟨(mem_powersetCard.mp size).2,disj,rfl⟩
  · rintro ⟨size,disj,eq⟩
    apply mem_map.mpr
    refine ⟨z.1,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,eq ▸ disj⟩,?_⟩
    exact Prod.ext rfl eq.symm

theorem shift_target_census {g : G} (ne : g≠1) {k : ℕ} (two : 2≤k) :
    (shiftTargets g k).card≤(Fintype.card G).choose k ∧
    (Fintype.card G).choose k≤(shiftTargets g k).card+
      Fintype.card G*((Fintype.card G-2).choose (k-2)) := by
  let U := (univ : Finset G).powersetCard k
  let link := fun x : G => U.filter fun A => ({x,x*g}:Finset G)⊆A
  have distinct (x : G) : x≠x*g := fun h => ne (mul_eq_left.mp h.symm)
  have size (x : G) : ({x,x*g}:Finset G).card=2 := card_pair (distinct x)
  have count (x : G) : (link x).card=(Fintype.card G-2).choose (k-2) := by
    simpa only [link,U,size,card_univ] using
      card_filter_powersetCard_subset ({x,x*g}:Finset G) univ k (subset_univ _) (by simpa only [size] using two)
  have cover : U.filter (fun A => ¬Disjoint A (rightImage A g))⊆univ.biUnion link := by
    intro A h
    obtain ⟨mem,touch⟩ := mem_filter.mp h
    obtain ⟨y,hy,hg⟩ := not_disjoint_iff.mp touch
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hg
    have contained : ({x,x*g}:Finset G)⊆A :=
      insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem,contained⟩⟩
  have bound := (card_le_card cover).trans (card_biUnion_le ..)
  simp only [count,sum_const,nsmul_eq_mul,card_univ,Nat.cast_id] at bound
  have total := card_filter_add_card_filter_not (s:=U) (fun A => Disjoint A (rightImage A g))
  change (separatedStarts g k).card+_=_ at total
  rw [show U.card=(Fintype.card G).choose k by simp [U]] at total
  rw [shift_target_card]
  omega

#print axioms separatedStarts
#print axioms shiftTargets
#print axioms shift_target_card
#print axioms mem_shift_targets
#print axioms shift_target_census
end
end Erdos722.PrescribedInvolution
