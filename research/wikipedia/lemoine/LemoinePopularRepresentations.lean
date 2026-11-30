import LemoineMatchingMoments
import LemoinePositiveFraction

/-! # A positive proportion of odd integers with many balanced Lemoine representations -/

open Finset Filter Real
namespace Lemoine.RepresentationCounts

noncomputable def popularBalanced (X : ℕ) : Finset ℕ :=
  (oddInterval X).filter fun n ↦ (X:ℝ) ≤ 2048*weight X n

noncomputable def represented (X : ℕ) : Finset ℕ := by
  classical
  exact (oddInterval X).filter fun n ↦ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+2*q=n

theorem mem_balanced {X n q : ℕ} : q ∈ balancedWitnesses X n ↔
    ∃ p : ℕ, p ∈ dyadicPrimes (X/3) ∧ q ∈ dyadicPrimes (X/3) ∧ p+2*q=n := by
  constructor
  · intro h
    obtain ⟨hw,hq,hp⟩ := mem_filter.mp h
    obtain ⟨p,_,_,rfl⟩ := witness_iff.mp hw
    exact ⟨p,by simpa using hp,hq,rfl⟩
  · rintro ⟨p,hp,hq,rfl⟩
    exact mem_filter.mpr ⟨witness_iff.mpr ⟨p,(mem_filter.mp hp).2,(mem_filter.mp hq).2,rfl⟩,
      hq,by simpa using hp⟩

theorem popular_iff {X n : ℕ} : n ∈ popularBalanced X ↔
    (X<n ∧ n≤2*X) ∧ Odd n ∧
    (X:ℝ) ≤ 2048*(log (2*(X:ℝ)))^2*((balancedWitnesses X n).card:ℝ) := by
  rw [popularBalanced, Finset.mem_filter, oddInterval, Finset.mem_filter, Finset.mem_Ioc]
  have eq : 2048*weight X n =
      2048*(log (2*(X:ℝ)))^2*((balancedWitnesses X n).card:ℝ) := by
    unfold weight
    ring
  rw [eq]
  tauto

theorem many_balanced : ∀ᶠ X : ℕ in atTop,
    (X:ℝ) ≤ 4*1024^2*momentConstant*((popularBalanced X).card:ℝ) := by
  filter_upwards [matching_moments,eventually_gt_atTop (0:ℕ)] with X moments xp
  have size : (oddInterval X).card ≤ X := by
    have h := card_le_card (filter_subset Odd (Ioc X (2*X)))
    rw [Nat.card_Ioc] at h
    exact h.trans (by omega)
  have h := many_large_values (oddInterval X) (weight X) (X:=(X:ℝ)) (A:=1024)
    (C:=momentConstant) (by exact_mod_cast xp) (by exact_mod_cast size) moments.1 moments.2
  simpa only [popularBalanced,show (2:ℝ)*1024=2048 by norm_num] using h

theorem popular_subset_represented {X : ℕ} (xp : 0<X) : popularBalanced X ⊆ represented X := by
  intro n hn
  obtain ⟨oddInt,threshold⟩ := mem_filter.mp hn
  have many : (balancedWitnesses X n).Nonempty := by
    apply card_pos.mp
    by_contra! zero
    have empty : (balancedWitnesses X n).card=0 := by omega
    have : (X:ℝ) ≤ 0 := by simpa [weight,empty] using threshold
    exact (not_le_of_gt (by exact_mod_cast xp : 0<(X:ℝ))) this
  obtain ⟨q,hq⟩ := many
  obtain ⟨p,pr,qr,eq⟩ := witness_iff.mp (mem_filter.mp hq).1
  classical
  exact mem_filter.mpr ⟨oddInt,p,q,pr,qr,eq⟩

theorem positive_proportion : ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
    c*X ≤ ((popularBalanced X).card:ℝ) ∧ c*X ≤ ((represented X).card:ℝ) := by
  let D : ℝ := 4*1024^2*momentConstant
  have pos : 0<D := by dsimp [D,momentConstant]; positivity
  refine ⟨D⁻¹,inv_pos.mpr pos,?_⟩
  filter_upwards [many_balanced,eventually_gt_atTop (0:ℕ)] with X many xp
  have h : D⁻¹*(X:ℝ) ≤ (popularBalanced X).card := by
    rw [←div_eq_inv_mul,div_le_iff₀ pos]
    simpa only [D,mul_comm _ (4*1024^2*momentConstant)] using many
  exact ⟨h,h.trans (by exact_mod_cast card_le_card (popular_subset_represented xp))⟩

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.mem_balanced
#print axioms Lemoine.RepresentationCounts.popular_iff
#print axioms Lemoine.RepresentationCounts.many_balanced
#print axioms Lemoine.RepresentationCounts.popular_subset_represented
#print axioms Lemoine.RepresentationCounts.positive_proportion
