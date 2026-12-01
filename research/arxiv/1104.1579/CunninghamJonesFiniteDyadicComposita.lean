import CunninghamJonesTameLinearDisjoint
import CunninghamJonesFiniteConductorProducts

/-! Composita of finitely many dyadic Jones fields. The empty bank gives
the ground field. The index type distinguishes repeated degrees. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open IntermediateField Module
open scoped Function
noncomputable section

abbrev indexBank {ι : Type*} (S : Finset ι) (f : ι → ℕ) := S.sup (fun i => jonesClosure (f i))

theorem bank_conductor {ι : Type*} (S : Finset ι) (f : ι → ℕ) (pos : ∀ i∈S, 0<f i) :
    indexBank S f=radicalClosure (S.lcm (fun i => tameConductor (f i))) ∧
    Odd (S.lcm (fun i => tameConductor (f i))) ∧
    orderOf (2:ZMod (S.lcm (fun i => tameConductor (f i))))=S.lcm f := by
  classical
  induction S using Finset.induction with
  | empty =>
    change ⊥=radicalClosure 1 ∧ Odd 1 ∧ orderOf (2:ZMod 1)=1
    exact ⟨radical_one.symm,by decide,order_two_mersenne (by decide : 0<1)⟩
  | insert x S nx ih =>
    have xp := pos x (Finset.mem_insert_self ..)
    obtain ⟨field,od,ord⟩ := ih (fun i hi => pos i (Finset.mem_insert_of_mem hi))
    simp only [indexBank,Finset.sup_insert,Finset.lcm_insert,lcm_eq_nat_lcm]
    change jonesClosure (f x)⊔indexBank S f=_ ∧ _ ∧ _
    rw [field,radical_compositum (conductor_pos xp) od.pos]
    have modEq : (insert x S).lcm (fun i => tameConductor (f i))=
        (tameConductor (f x)).lcm (S.lcm (fun i => tameConductor (f i))) := Finset.lcm_insert
    refine ⟨rfl,odd_lcm (conductor_odd xp) od,?_⟩
    exact (congrArg (fun n => orderOf (2:ZMod n)) modEq).trans
      ((order_two_lcm _ _).trans (congrArg₂ Nat.lcm (order_two_mersenne xp) ord))

theorem bank_degree {ι : Type*} (S : Finset ι) (f : ι → ℕ) (pos : ∀ i∈S, 0<f i) :
    finrank ℚ_[2] (indexBank S f)=S.lcm f * S.lcm (fun i => tameConductor (f i)) := by
  obtain ⟨field,od,ord⟩ := bank_conductor S f pos
  rw [field,binomial_splitting_degree od,ord]

theorem bank_degree_product_iff {ι : Type*} (S : Finset ι) (f : ι → ℕ) (pos : ∀ i∈S, 0<f i) :
    finrank ℚ_[2] (indexBank S f)=S.prod (fun i => finrank ℚ_[2] (jonesClosure (f i))) ↔
      Set.Pairwise ↑S (Nat.Coprime.onFun f) := by
  have products : S.prod (fun i => finrank ℚ_[2] (jonesClosure (f i)))=
      S.prod f*S.prod (fun i => tameConductor (f i)) := by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i hi => jones_degree (pos i hi))
  rw [products,bank_degree S f pos]
  constructor
  · intro eq
    have cp : 0<S.prod (fun i => tameConductor (f i)) :=
      Finset.prod_pos (fun i hi => conductor_pos (pos i hi))
    have le := Nat.le_of_dvd cp (S.lcm_dvd_prod (fun i => tameConductor (f i)))
    have lower : S.prod f*S.prod (fun i => tameConductor (f i))≤
        S.lcm f*S.prod (fun i => tameConductor (f i)) := eq ▸ Nat.mul_le_mul_left (S.lcm f) le
    exact pairwise_of_lcm_product S f pos (Nat.le_antisymm
      (Nat.le_of_dvd (Finset.prod_pos pos) (S.lcm_dvd_prod f)) (Nat.le_of_mul_le_mul_right lower cp))
  · intro pair
    rw [S.lcm_eq_prod pair,S.lcm_eq_prod (conductor_pairwise pair)]

#print axioms bank_conductor
#print axioms bank_degree_product_iff
end
end CunninghamChain.JonesFactorCounting.TameFields
