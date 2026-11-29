import HosoyaOddQuadraticTruncations
import HosoyaOddInfiniteProduct

/-! Isolating the two exceptional primes and passing to the Stephens product. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.QuadraticCRT
open Finset Filter Topology
open scoped Classical
noncomputable section

def others (s : Finset Nat.Primes) := (s.erase five).erase eleven

private theorem distinct : five≠eleven := fun h => (by decide : (5:ℕ)≠11) (congrArg Subtype.val h)
private theorem padded_eq (s : Finset Nat.Primes) : padded s=insert five (insert eleven (others s)) := by
  ext l
  by_cases a : l=five <;> by_cases b : l=eleven <;> simp [padded,others,a,b]

/-- On all other components the ordinary and character-weighted means have the same factor. -/
theorem split_survival (s : Finset Nat.Primes) (v : ℕ → ℝ) :
    survival s v=((3*(1-mass s v five)*(1-mass s v eleven)+mass s v five*mass s v eleven)/4)*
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
  unfold survival
  rw [padded_eq]
  simp only [prod_insert n5',prod_insert n11,or_true,true_or,if_true,plain,signed]
  ring

theorem full_survival (s : Finset Nat.Primes) (h5 : five∈s) (h11 : eleven∈s) :
    survival s fullMass=(235469/313922:ℝ)*∏ l∈s, (1-fullMass l.val) := by
  rw [split_survival]
  have prod : (∏ l∈s, (1-fullMass l.val))=
      (1-fullMass 5)*(1-fullMass 11)*∏ l∈others s,(1-fullMass l.val) := by
    have a := prod_erase_mul s (fun l : Nat.Primes => 1-fullMass l.val) h5
    have b := prod_erase_mul (s.erase five) (fun l : Nat.Primes => 1-fullMass l.val)
      (mem_erase.mpr ⟨Ne.symm distinct,h11⟩ : eleven∈s.erase five)
    rw [←a,←b]
    unfold others
    change (_ * (1-fullMass 11))*(1-fullMass 5)=_
    ring
  rw [prod]
  simp only [mass,if_pos h5,if_pos h11]
  change ((3*(1-fullMass 5)*(1-fullMass 11)+fullMass 5*fullMass 11)/4)*_ = _
  norm_num [fullMass]
  ring

theorem finite_cover {c : ℝ} (hc : c<1-(235469/224230:ℝ)*(∏' l : Nat.Primes, (1-fullMass l.val))) :
    ∃ s : Finset Nat.Primes, (∀ l∈s, Odd l.val) ∧ c<1-survival s fullMass := by
  let v := ∏' l : OddPrime, (1-fullMass l.val.val)
  have limit : Tendsto (fun t : Finset OddPrime => ∏ i∈t, (1-fullMass i.val.val)) atTop (𝓝 v) := odd_product_converges
  have h : c<1-(235469/313922:ℝ)*v := by
    unfold v
    rw [odd_euler_stephens]
    convert hc using 1
    ring
  have above := ((tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(235469/313922:ℝ))).mul limit)).eventually_const_lt h
  let f : OddPrime := ⟨five,by decide⟩
  let e : OddPrime := ⟨eleven,by decide⟩
  obtain ⟨t,ht,incl⟩ := (above.and (eventually_ge_atTop ({f,e}:Finset OddPrime))).exists
  let emb : OddPrime ↪ Nat.Primes := ⟨Subtype.val,Subtype.val_injective⟩
  let s := t.map emb
  have hm (l : OddPrime) (mem : l∈t) : l.val∈s := mem_map.mpr ⟨l,mem,rfl⟩
  have h5 : five∈s := hm f (incl (by simp))
  have h11 : eleven∈s := hm e (incl (by simp))
  refine ⟨s,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    exact i.property
  · rw [full_survival s h5 h11,show s=t.map emb from rfl,prod_map]
    exact ht

theorem finite_witness : ∃ s : Finset Nat.Primes, (∀ l∈s, Odd l.val) ∧
    39/100 < 1-survival s fullMass := by
  let ps : List Nat.Primes := [⟨3,by decide⟩,five,⟨7,by decide⟩,eleven,⟨13,by decide⟩,
    ⟨17,by decide⟩,⟨19,by decide⟩,⟨23,by decide⟩,⟨29,by decide⟩]
  let s := ps.toFinset
  have h5 : five∈s := by decide
  have h11 : eleven∈s := by decide
  refine ⟨s,?_,?_⟩
  · intro l hl
    have ok : ∀ i : s, Odd i.val.val := by decide
    exact ok ⟨l,hl⟩
  · rw [full_survival s h5 h11]
    rw [show s=ps.toFinset from rfl,List.prod_toFinset _ (by decide : ps.Nodup)]
    norm_num [ps,List.map,List.prod_cons,fullMass,five,eleven]

#print axioms finite_witness

#print axioms split_survival
#print axioms full_survival
#print axioms finite_cover
end
end Arxiv.«2211.10788».OddHosoyaAction.QuadraticCRT
