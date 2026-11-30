import HosoyaPrimeIndexEulerFactors
import HosoyaOddQuadraticProduct

/-! Passage from finite equality tests to the signed infinite product. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Finset Filter Topology OddHosoyaAction OddHosoyaAction.QuadraticCRT
open scoped Classical
noncomputable section

private theorem distinct : five≠eleven := fun h => (by decide : (5:ℕ)≠11) (congrArg Subtype.val h)
private theorem padded_eq (s : Finset Nat.Primes) : padded s=insert five (insert eleven (others s)) := by
  ext l
  by_cases a : l=five <;> by_cases b : l=eleven <;> simp [padded,others,a,b]

/-- On all other components the ordinary and character-weighted means have the same factor. -/
theorem split_symmetric_mass (s : Finset Nat.Primes) (v : ℕ → ℝ) :
    symmetricMass s v=(((1-mass s v five)*(1-mass s v eleven)+mass s v five*mass s v eleven)/2)*
      ∏ l∈others s, (1-v l.val) := by
  have n5 : five∉others s := by simp [others]
  have n11 : eleven∉others s := by simp [others]
  have n5' : five∉insert eleven (others s) := by simp [distinct,n5]
  have plain : (∏ l∈others s, (1-mass s v l))=∏ l∈others s, (1-v l.val) := by
    apply prod_congr rfl
    intro l hl
    have mem := (mem_erase.mp (mem_erase.mp hl).2).2
    rw [mass,if_pos mem]
  have signed : (∏ l∈others s, (if l=five ∨ l=eleven then -mass s v l else 1-mass s v l))=∏ l∈others s, (1-v l.val) := by
    rw [←plain]
    apply prod_congr rfl
    intro l hl
    have h := mem_erase.mp hl
    rw [if_neg (not_or.mpr ⟨(mem_erase.mp h.2).1,h.1⟩)]
  unfold symmetricMass
  rw [padded_eq]
  simp only [prod_insert n5',prod_insert n11,or_true,true_or,if_true,plain,signed]
  ring

theorem full_symmetric_mass (s : Finset Nat.Primes) (h5 : five∈s) (h11 : eleven∈s) :
    symmetricMass s (fun l => 2*fullMass l)=(37333/74556:ℝ)*∏ l∈s, (1-2*fullMass l.val) := by
  rw [split_symmetric_mass]
  have prod : (∏ l∈s, (1-2*fullMass l.val))=
      (1-2*fullMass 5)*(1-2*fullMass 11)*∏ l∈others s,(1-2*fullMass l.val) := by
    have a := prod_erase_mul s (fun l : Nat.Primes => 1-2*fullMass l.val) h5
    have b := prod_erase_mul (s.erase five) (fun l : Nat.Primes => 1-2*fullMass l.val)
      (mem_erase.mpr ⟨Ne.symm distinct,h11⟩ : eleven∈s.erase five)
    rw [←a,←b]
    unfold others
    change (_ * (1-2*fullMass 11))*(1-2*fullMass 5)=_
    ring
  rw [prod]
  simp only [mass,if_pos h5,if_pos h11]
  change (((1-2*fullMass 5)*(1-2*fullMass 11)+(2*fullMass 5)*(2*fullMass 11))/2)*_ = _
  norm_num [fullMass]
  ring


private theorem factor_bounds (l : Nat.Primes) : 0≤1-2*fullMass l.val ∧ 1-2*fullMass l.val≤1 := by
  have two : (2:ℝ)≤l.val := by exact_mod_cast l.property.two_le
  have sq : 4≤(l.val:ℝ)^2 := by nlinarith [sq_nonneg ((l.val:ℝ)-2)]
  have cu : 4*(l.val:ℝ)≤(l.val:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right sq (show 0≤(l.val:ℝ) by positivity)]
  have den : 0 < (l.val:ℝ)^3-1 := by linarith
  unfold fullMass
  constructor
  · apply sub_nonneg.mpr
    rw [←mul_div_assoc,div_le_one den]
    linarith
  · exact sub_le_self _ (by positivity)

theorem symmetric_product_converges :
    HasProd (fun l : OddPrime => 1-2*fullMass l.val.val) (∏' l : OddPrime, (1-2*fullMass l.val.val)) := by
  let f := fun s : Finset OddPrime => ∏ l∈s, (1-2*fullMass l.val.val)
  have anti : Antitone f := fun s t sub => prod_le_prod_of_subset_of_le_one sub
    (fun l _ => (factor_bounds l.val).1) (fun l _ _ => (factor_bounds l.val).2)
  have bounded : BddBelow (Set.range f) :=
    ⟨0,fun _ ⟨s,eq⟩ => eq ▸ prod_nonneg (fun l _ => (factor_bounds l.val).1)⟩
  have h : HasProd (fun l : OddPrime => 1-2*fullMass l.val.val) (⨅ s, f s) := tendsto_atTop_ciInf anti bounded
  rw [h.tprod_eq]; exact h


def primeIndexUpper : ℝ := (37333/74556:ℝ)*∏' l : OddPrime, (1-2*fullMass l.val.val)

theorem finite_symmetric_bound {c : ℝ} (hc : primeIndexUpper<c) :
    ∃ s : Finset Nat.Primes, (∀ l∈s, Odd l.val) ∧ symmetricMass s (fun l => 2*fullMass l)<c := by
  have below := (symmetric_product_converges.const_mul (37333/74556:ℝ)).eventually_lt_const hc
  let f : OddPrime := ⟨five,by decide⟩
  let e : OddPrime := ⟨eleven,by decide⟩
  obtain ⟨t,ht,incl⟩ := (below.and (eventually_ge_atTop ({f,e}:Finset OddPrime))).exists
  let emb : OddPrime ↪ Nat.Primes := ⟨Subtype.val,Subtype.val_injective⟩
  let s := t.map emb
  have hm (l : OddPrime) (mem : l∈t) : l.val∈s := mem_map.mpr ⟨l,mem,rfl⟩
  refine ⟨s,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    exact i.property
  · rw [full_symmetric_mass s (hm f (incl (by simp))) (hm e (incl (by simp))),
      show s=t.map emb from rfl,prod_map]
    exact ht

theorem nine_prime_bound : ∃ s : Finset Nat.Primes, (∀ l∈s, Odd l.val) ∧
    symmetricMass s (fun l => 2*fullMass l)<81/250 := by
  let ps : List Nat.Primes := [⟨3,by decide⟩,five,⟨7,by decide⟩,eleven,⟨13,by decide⟩,
    ⟨17,by decide⟩,⟨19,by decide⟩,⟨23,by decide⟩,⟨29,by decide⟩]
  let s := ps.toFinset
  have h5 : five∈s := by decide
  have h11 : eleven∈s := by decide
  refine ⟨s,?_,?_⟩
  · intro l hl
    have ok : ∀ i : s, Odd i.val.val := by decide
    exact ok ⟨l,hl⟩
  · rw [full_symmetric_mass s h5 h11,show s=ps.toFinset from rfl,List.prod_toFinset _ (by decide : ps.Nodup)]
    norm_num [ps,List.map,List.prod_cons,fullMass,five,eleven]

#print axioms split_symmetric_mass
#print axioms full_symmetric_mass
#print axioms symmetric_product_converges
#print axioms finite_symmetric_bound
#print axioms nine_prime_bound
end
end Arxiv.«2211.10788».AlmostPrimeSupport
