import TaxicabQuinticOriginalObstructions
import TaxicabQuinticCommonMagnitude

/-! Minimality of the original two-representation taxicab number forces pairwise
coprime gcds of its positive unordered representations. -/
namespace Taxicab.FifthPowerFactors
open Finset

def fifthPrimes (x : ℕ) := x.primeFactors.filter fun p => p^5 ∣ x

private theorem lower_pair {x d : ℕ} {z : ℕ × ℕ} (hz : z∈reps x)
    (da : d ∣ z.1) (db : d ∣ z.2) :
    ∃ v∈reps (x/d^5), scale d v=z := by
  obtain ⟨pos,ord,val⟩ := mem_reps.mp hz
  obtain ⟨a,ha⟩ := da
  obtain ⟨b,hb⟩ := db
  have dp : 0<d := by by_contra! e; rw [show d=0 by omega,zero_mul] at ha; omega
  have ap : 0<a := by by_contra! e; rw [show a=0 by omega,mul_zero] at ha; omega
  have ab : a≤b := by rw [ha,hb] at ord; exact Nat.le_of_mul_le_mul_left ord dp
  have eq : x=(a^5+b^5)*d^5 := by rw [← val,ha,hb]; ring
  exact ⟨(a,b),mem_reps.mpr ⟨ap,ab,by rw [eq,Nat.mul_div_cancel _ (by positivity)]⟩,
    Prod.ext ha.symm hb.symm⟩

theorem least_gcd_coprime {x : ℕ} (least : IsTaxicabFor 5 2 2 x) {z w : ℕ × ℕ}
    (hz : z∈reps x) (hw : w∈reps x) (ne : z≠w) :
    (z.1.gcd z.2).Coprime (w.1.gcd w.2) := by
  apply Nat.coprime_of_dvd
  intro p hp dz dw
  obtain ⟨v,hv,ev⟩ := lower_pair hz (dz.trans (Nat.gcd_dvd_left ..)) (dz.trans (Nat.gcd_dvd_right ..))
  obtain ⟨u,hu,eu⟩ := lower_pair hw (dw.trans (Nat.gcd_dvd_left ..)) (dw.trans (Nat.gcd_dvd_right ..))
  have diff : v≠u := fun eq => ne (ev.symm.trans ((congrArg (scale p) eq).trans eu))
  have two := (original_multiplicity _ 2).mpr (one_lt_card.mpr ⟨v,hv,u,hu,diff⟩)
  have xy : x≤x/p^5 := least.2 two
  obtain ⟨zp,_,val⟩ := mem_reps.mp hz
  have xp : 0<x := by rw [← val]; positivity
  have small := Nat.div_lt_self xp (one_lt_pow₀ hp.one_lt (by decide : 5≠0))
  omega

theorem least_count {x : ℕ} (least : IsTaxicabFor 5 2 2 x) :
    (reps x).card ≤ (eligible x).card.choose ((eligible x).card/2)+(fifthPrimes x).card := by
  let F := (reps x).filter fun z => ¬z.1.Coprime z.2
  let tag := fun z : ℕ × ℕ => (z.1.gcd z.2).minFac
  have info {z : ℕ × ℕ} (hz : z∈F) : (tag z).Prime ∧ tag z ∣ z.1.gcd z.2 ∧ tag z ∈ fifthPrimes x := by
    obtain ⟨rep,non⟩ := mem_filter.mp hz
    have prime := Nat.minFac_prime (show z.1.gcd z.2 ≠ 1 from non)
    have dvd := Nat.minFac_dvd (z.1.gcd z.2)
    have l := pow_dvd_pow_of_dvd (dvd.trans (Nat.gcd_dvd_left ..)) 5
    have r := pow_dvd_pow_of_dvd (dvd.trans (Nat.gcd_dvd_right ..)) 5
    obtain ⟨p,_,val⟩ := mem_reps.mp rep
    have xp : x≠0 := by rw [← val]; positivity
    have pow : (tag z)^5 ∣ x := val ▸ dvd_add l r
    exact ⟨prime,dvd,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨prime,(dvd_pow_self (tag z) (by decide : 5≠0)).trans pow,xp⟩,pow⟩⟩
  have inj : Set.InjOn tag F := by
    intro z hz w hw eq
    by_contra ne
    have cop := least_gcd_coprime least (mem_filter.mp hz).1 (mem_filter.mp hw).1 ne
    have l := (info hz).2.1
    have r := (info hw).2.1
    rw [← eq] at r
    exact (info hz).1.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd l r)
  have sub : F.image tag ⊆ fifthPrimes x := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (info hz).2.2
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  have add : (primitiveReps x).card+F.card=(reps x).card := card_filter_add_card_filter_not ..
  rw [← add]
  exact Nat.add_le_add (primitive_count x) bound

theorem least_obstruction {x : ℕ} (least : IsTaxicabFor 5 2 2 x) :
    0<(eligible x).card ∧ ((∃ p : ℕ, p.Prime ∧ p^5 ∣ x) ∨ 3≤(eligible x).card) := by
  refine ⟨?_,fifth_power_or_three least.1⟩
  by_contra! none
  exact (no_eligible_classification (by omega : (eligible x).card=0)).2 least.1

#print axioms Taxicab.FifthPowerFactors.least_gcd_coprime
#print axioms Taxicab.FifthPowerFactors.least_count
#print axioms Taxicab.FifthPowerFactors.least_obstruction
end Taxicab.FifthPowerFactors
