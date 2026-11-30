import ThetaReciprocalCutoff

/-! Additive collisions of the modular inverse graph, with the degenerate zero-sum fiber isolated. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaInverseGraphCollisions
variable {p : ℕ} [Fact p.Prime]
abbrev U (p : ℕ) := (ZMod p)ˣ
abbrev Pair (p : ℕ) := U p × U p
def total (t : Pair p) : ZMod p := t.1.val+t.2.val
def invTotal (t : Pair p) : ZMod p := t.1.val⁻¹+t.2.val⁻¹
def fiber (t : Pair p) : Finset (Pair p) := univ.filter (fun u => total t=total u ∧ invTotal t=invTotal u)
def opposite (p : ℕ) [Fact p.Prime] : Finset (Pair p) := univ.filter (fun t => total t=0)

lemma relation (t : Pair p) : invTotal t*(t.1.val*t.2.val)=total t := by
  dsimp [invTotal,total]
  field_simp [t.1.ne_zero,t.2.ne_zero]
  ring

lemma regular {t u : Pair p} (nonzero : total t≠0) (m : u∈fiber t) : u=t ∨ u=t.swap := by
  have h := (mem_filter.mp m).2
  have nz : invTotal t≠0 := by intro e;exact nonzero (by rw [←relation t,e,zero_mul])
  have prod : t.1.val*t.2.val=u.1.val*u.2.val := (mul_right_inj' nz).mp (by
    calc invTotal t*(t.1.val*t.2.val)=total t := relation t
         _=total u := h.1
         _=invTotal t*(u.1.val*u.2.val) := h.2 ▸ (relation u).symm)
  have sum : t.1.val+t.2.val=u.1.val+u.2.val := h.1
  have zero : (u.1.val-t.1.val)*(u.1.val-t.2.val)=0 := by
    linear_combination prod-u.1.val*sum
  rcases mul_eq_zero.mp zero with e|e
  · left
    have e' := sub_eq_zero.mp e
    exact Prod.ext (Units.ext e') (Units.ext (by linear_combination -sum - e'))
  · right
    have e' := sub_eq_zero.mp e
    exact Prod.ext (Units.ext e') (Units.ext (by change u.2.val=t.1.val;linear_combination -sum - e'))

lemma regular_card {t : Pair p} (hz : total t≠0) : (fiber t).card≤2 := by
  apply (card_le_card (t:={t,t.swap}) ?_).trans card_le_two
  intro u m
  simpa only [mem_insert,mem_singleton] using regular hz m

lemma opposite_card : (opposite p).card≤p-1 := by
  have inj : Set.InjOn Prod.fst (opposite p : Set (Pair p)) := by
    intro u mu t mt e
    have u0 := (mem_filter.mp mu).2
    have t0 := (mem_filter.mp mt).2
    change u.1.val+u.2.val=0 at u0
    change t.1.val+t.2.val=0 at t0
    have e' := congrArg (fun z : U p => z.val) e
    exact Prod.ext e (Units.ext (by linear_combination u0-t0-e'))
  calc (opposite p).card=((opposite p).image Prod.fst).card := (card_image_of_injOn inj).symm
       _≤(univ : Finset (U p)).card := card_le_card (subset_univ _)
       _=p-1 := by simp [Nat.totient_prime (Fact.out : p.Prime)]

theorem energy : ∑ t : Pair p,(fiber t).card≤3*(p-1)^2 := by
  classical
  let z := opposite p
  have bad {t : Pair p} (m : t∈z) : (fiber t).card≤p-1 := by
    apply (card_le_card (t:=z) ?_).trans opposite_card
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hu).2.1.symm.trans (mem_filter.mp m).2)⟩
  have good {t : Pair p} (m : t∉z) : (fiber t).card≤2 := regular_card (fun e => m (mem_filter.mpr ⟨mem_univ _,e⟩))
  have ub : ∑ t : Pair p,(fiber t).card≤∑ t : Pair p,((if t∈z then p-1 else 0)+2) := by
    apply sum_le_sum
    intro t _
    by_cases h : t∈z
    · simpa only [if_pos h] using (bad h).trans (Nat.le_add_right (p-1) 2)
    · simpa only [if_neg h,zero_add] using good h
  apply ub.trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,filter_mem_eq_inter,univ_inter]
  have size : (univ : Finset (Pair p)).card=(p-1)^2 := by simp [Nat.totient_prime (Fact.out : p.Prime),sq,Pair,U]
  rw [size]
  simp only [nsmul_eq_mul]
  have small := Nat.mul_le_mul_right (p-1) (opposite_card (p:=p))
  dsimp only [z]
  nlinarith only [small]

end Arxiv.«2501.03234».ThetaInverseGraphCollisions
#print axioms Arxiv.«2501.03234».ThetaInverseGraphCollisions.energy
