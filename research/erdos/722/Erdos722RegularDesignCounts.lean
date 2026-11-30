import Erdos722IndependentBlockRefinements
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Pair counting for linear block families and the first possible order of a pair design. -/
namespace Erdos722.RegularPacking
open Finset BlockRefinements
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem linear_pair_count (D : Finset (Finset X)) {k : ℕ} (uniform : ∀ A∈D,A.card=k)
    (meet : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card≤1) :
    D.card*k.choose 2 ≤ (Fintype.card X).choose 2 := by
  let F (A : Finset X) := A.powersetCard 2
  have apart : (D : Set (Finset X)).PairwiseDisjoint F := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro T ta tb
    obtain ⟨sa,sz⟩ := mem_powersetCard.mp ta
    have s : T⊆A∩B := fun x hx => mem_inter.mpr ⟨sa hx,(mem_powersetCard.mp tb).1 hx⟩
    have bound := (card_le_card s).trans (meet A ha B hb ne)
    omega
  have sub : D.biUnion F ⊆ (univ : Finset X).powersetCard 2 := by
    intro T ht
    obtain ⟨A,_,hA⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hA).2⟩
  have count := card_le_card sub
  rw [card_biUnion apart,card_powersetCard,card_univ] at count
  have eq (B) (h : B∈D) : (F B).card=k.choose 2 := by simp [F,uniform B h]
  rwa [sum_congr rfl eq,sum_const,nsmul_eq_mul,Nat.cast_id] at count

theorem linear_block_bound {b v k q : ℕ} (count : b*k.choose 2 ≤ v.choose 2)
    (pos : 0<q) (cost : q≤k.choose 2) :
    (b:ℝ)≤(v:ℝ)*(v-1)/(2*q) := by
  have h : (b:ℝ)*q ≤ (v.choose 2:ℝ) := by exact_mod_cast (Nat.mul_le_mul_left b cost).trans count
  rw [Nat.cast_choose_two] at h
  have qp : 0<(q:ℝ) := by exact_mod_cast pos
  apply (le_div_iff₀ (by positivity)).2
  nlinarith

omit [Fintype X] in
theorem design_meet {D : Finset (Finset X)} {k : ℕ} (des : D.IsBlockDesign 2 k) :
    ∀ A∈D,∀ B∈D,A≠B → (A∩B).card≤1 := by
  intro A a B b ne
  by_contra! many
  exact ne (unique_carrier des (by omega : 2≤(A∩B).card) a b inter_subset_left inter_subset_right)

theorem order_of_external_point {D : Finset (Finset X)} {k : ℕ} (des : D.IsBlockDesign 2 k)
    {A : Finset X} (a : A∈D) {x : X} (outside : x∉A) :
    k*(k-1)+1≤Fintype.card X := by
  have existsLine (y : A) : ∃ B∈D,x∈B ∧ (y:X)∈B := by
    have ne : x≠(y:X) := fun e => outside (e.symm ▸ y.property)
    obtain ⟨B,⟨b,sub⟩,_⟩ := des.2 {x,(y:X)} (by simp [ne])
    exact ⟨B,b,sub (by simp),sub (by simp)⟩
  choose L lines atX atY using existsLine
  have inj : Function.Injective L := by
    intro i j eq
    by_contra ne
    have diff : (i:X)≠(j:X) := fun h => ne (Subtype.ext h)
    have py : (j:X)∈L i := eq ▸ atY j
    have same : L i=A := unique_carrier des (by simp [diff] : 2≤({(i:X),(j:X)}:Finset X).card)
      (lines i) a (by simp [insert_subset_iff,atY i,py]) (by simp [insert_subset_iff])
    exact outside (same ▸ atX i)
  let F (i : A) := (L i).erase x
  have apart : (↑(univ : Finset A) : Set A).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro y yi yj
    obtain ⟨yx,hi⟩ := mem_erase.mp yi
    have hj := (mem_erase.mp yj).2
    exact ne (inj (unique_carrier des (by simp [yx] : 2≤({y,x}:Finset X).card) (lines i) (lines j)
      (by simp [insert_subset_iff,hi,atX i]) (by simp [insert_subset_iff,hj,atX j])))
  have sub : univ.biUnion F ⊆ (univ : Finset X).erase x := by
    intro y hy
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩
  have cnt := card_le_card sub
  rw [card_biUnion apart,card_erase_of_mem (mem_univ x),card_univ] at cnt
  have eq (i : A) (_ : i∈(univ : Finset A)) : (F i).card=k-1 := by
    dsimp [F];rw [card_erase_of_mem (atX i),des.1 _ (lines i)]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_coe,des.1 _ a] at cnt
  have pos : 0<Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

#print axioms linear_pair_count
#print axioms linear_block_bound
#print axioms design_meet
#print axioms order_of_external_point
end
end Erdos722.RegularPacking
