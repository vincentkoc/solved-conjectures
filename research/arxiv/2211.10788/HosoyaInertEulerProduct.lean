import HosoyaInertTowers
import HosoyaOddInfiniteProduct

/-! The inert Euler product and its exact Stephens coefficient. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Inert
open Finset Filter Topology QuadraticCRT
open scoped Classical
noncomputable section

private theorem distinct : five≠eleven := fun e => (by decide : (5:ℕ)≠11) (congrArg Subtype.val e)

/-- Only the auxiliary eleven contributes a nontrivial special factor. -/
theorem finite_value (s : Finset Nat.Primes) (h5 : five∈s) (h11 : eleven∈s) (v : ℕ → ℝ) :
    finiteMass s v=(3-2*v 11)/8 * ∏ l∈others s, (1-v l.val) := by
  have a := prod_erase_mul s (localValue v) h5
  have b := prod_erase_mul (s.erase five) (localValue v) (mem_erase.mpr ⟨Ne.symm distinct,h11⟩ : eleven∈s.erase five)
  have tail : (∏ l∈others s, localValue v l)=∏ l∈others s, (1-v l.val) := by
    apply prod_congr rfl
    intro l hl
    have h := mem_erase.mp hl
    simp only [localValue,if_neg (mem_erase.mp h.2).1,if_neg h.1]
  unfold finiteMass
  rw [←a,←b,←show others s=(s.erase five).erase eleven from rfl,tail]
  simp only [localValue,if_neg (Ne.symm distinct),eq_self,if_true]
  change _=((3-2*v eleven.val)/8)*_
  ring

theorem full_value (s : Finset Nat.Primes) (h5 : five∈s) (h11 : eleven∈s) :
    finiteMass s fullMass=(61504/156961:ℝ)*∏ l∈s,(1-fullMass l.val) := by
  rw [finite_value s h5 h11]
  let f := fun l : Nat.Primes => 1-fullMass l.val
  change _=_*∏ l∈s,f l
  rw [←prod_erase_mul s f h5,←prod_erase_mul (s.erase five) f (mem_erase.mpr ⟨Ne.symm distinct,h11⟩)]
  change _=_*((∏ l∈others s, (1-fullMass l.val))*(1-fullMass 11)*(1-fullMass 5))
  norm_num [fullMass]
  ring

theorem finite_upper {c : ℝ} (hc : (61504/112115:ℝ)*(∏' l : Nat.Primes, (1-fullMass l.val))<c) :
    ∃ s : Finset Nat.Primes, five∈s ∧ eleven∈s ∧ (∀ l∈s, Odd l.val) ∧ finiteMass s fullMass<c := by
  let v := ∏' l : OddPrime, (1-fullMass l.val.val)
  have limit : Tendsto (fun t : Finset OddPrime => ∏ i∈t, (1-fullMass i.val.val)) atTop (𝓝 v) := odd_product_converges
  have h : (61504/156961:ℝ)*v<c := by
    unfold v
    rw [odd_euler_stephens]
    convert hc using 1
    ring
  have below := ((tendsto_const_nhds (x:=(61504/156961:ℝ))).mul limit).eventually_lt_const h
  let f : OddPrime := ⟨five,by decide⟩
  let e : OddPrime := ⟨eleven,by decide⟩
  obtain ⟨t,ht,incl⟩ := (below.and (eventually_ge_atTop ({f,e}:Finset OddPrime))).exists
  let emb : OddPrime ↪ Nat.Primes := ⟨Subtype.val,Subtype.val_injective⟩
  let s := t.map emb
  have hm (l : OddPrime) (mem : l∈t) : l.val∈s := mem_map.mpr ⟨l,mem,rfl⟩
  have h5 : five∈s := hm f (incl (by simp))
  have h11 : eleven∈s := hm e (incl (by simp))
  refine ⟨s,h5,h11,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    exact i.property
  · rw [full_value s h5 h11,show s=t.map emb from rfl,prod_map]
    exact ht

#print axioms finite_value
#print axioms full_value
#print axioms finite_upper
end
end Arxiv.«2211.10788».OddHosoyaAction.Inert
