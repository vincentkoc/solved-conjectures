import HosoyaOddQuarticTruncations

/-! The quartic correction to the finite and infinite Stephens products. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.QuarticCRT
open Finset Filter Topology QuadraticCRT
open scoped Classical
noncomputable section

private theorem distinct : five≠eleven := fun h => (by decide : (5:ℕ)≠11) (congrArg Subtype.val h)

theorem combined_value (s : Finset Nat.Primes) (h5 : five∈s) (h11 : eleven∈s) :
    1-survival s fullMass+residual s fullMass=1-(452299/627844:ℝ)*∏ l∈s,(1-fullMass l.val) := by
  have split (v : Nat.Primes → ℝ) : (∏ l∈s, v l)=v five*v eleven*∏ l∈others s,v l := by
    have a := prod_erase_mul s v h5
    have b := prod_erase_mul (s.erase five) v (mem_erase.mpr ⟨Ne.symm distinct,h11⟩ : eleven∈s.erase five)
    rw [←a,←b]
    unfold others
    ring
  have tail : (∏ l∈others s, localPass fullMass l)=∏ l∈others s, (1-fullMass l.val) := by
    apply prod_congr rfl
    intro l hl
    have h := mem_erase.mp hl
    exact if_neg (not_or.mpr ⟨(mem_erase.mp h.2).1,h.1⟩)
  rw [full_survival s h5 h11,residual,split (localPass fullMass),tail,split (fun l => 1-fullMass l.val)]
  change 1-235469/313922*((1-fullMass 5)*(1-fullMass 11)*_)+((1-2*fullMass 5)*(1-2*fullMass 11)*_)/32=_
  norm_num [fullMass,five,eleven]
  ring

theorem finite_cover_quartic {c : ℝ} (hc : c<1-(452299/448460:ℝ)*(∏' l : Nat.Primes, (1-fullMass l.val))) :
    ∃ s : Finset Nat.Primes, five∈s ∧ eleven∈s ∧ (∀ l∈s, Odd l.val) ∧
      c<1-survival s fullMass+residual s fullMass := by
  let v := ∏' l : OddPrime, (1-fullMass l.val.val)
  have limit : Tendsto (fun t : Finset OddPrime => ∏ i∈t, (1-fullMass i.val.val)) atTop (𝓝 v) := odd_product_converges
  have h : c<1-(452299/627844:ℝ)*v := by
    unfold v
    rw [odd_euler_stephens]
    convert hc using 1
    ring
  have above := ((tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(452299/627844:ℝ))).mul limit)).eventually_const_lt h
  let f : OddPrime := ⟨five,by decide⟩
  let e : OddPrime := ⟨eleven,by decide⟩
  obtain ⟨t,ht,incl⟩ := (above.and (eventually_ge_atTop ({f,e}:Finset OddPrime))).exists
  let emb : OddPrime ↪ Nat.Primes := ⟨Subtype.val,Subtype.val_injective⟩
  let s := t.map emb
  have hm (l : OddPrime) (mem : l∈t) : l.val∈s := mem_map.mpr ⟨l,mem,rfl⟩
  have h5 : five∈s := hm f (incl (by simp))
  have h11 : eleven∈s := hm e (incl (by simp))
  refine ⟨s,h5,h11,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    exact i.property
  · rw [combined_value s h5 h11,show s=t.map emb from rfl,prod_map]
    exact ht

theorem finite_witness_quartic : ∃ s : Finset Nat.Primes, five∈s ∧ eleven∈s ∧ (∀ l∈s, Odd l.val) ∧
    41/100 < 1-survival s fullMass+residual s fullMass := by
  let ps : List Nat.Primes := [⟨3,by decide⟩,five,⟨7,by decide⟩,eleven,⟨13,by decide⟩,⟨17,by decide⟩]
  let s := ps.toFinset
  have h5 : five∈s := by decide
  have h11 : eleven∈s := by decide
  refine ⟨s,h5,h11,?_,?_⟩
  · intro l hl
    have ok : ∀ i : s, Odd i.val.val := by decide
    exact ok ⟨l,hl⟩
  · rw [combined_value s h5 h11,show s=ps.toFinset from rfl,List.prod_toFinset _ (by decide : ps.Nodup)]
    norm_num [ps,List.map,List.prod_cons,fullMass,five,eleven]

#print axioms combined_value
#print axioms finite_cover_quartic
#print axioms finite_witness_quartic
end
end Arxiv.«2211.10788».OddHosoyaAction.QuarticCRT
