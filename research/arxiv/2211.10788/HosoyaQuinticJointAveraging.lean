import HosoyaQuarticRootAction

/-! A uniform translation action preserves any weight fixed by its lifts. -/
namespace Arxiv.«2211.10788».QuinticJointLaw
open Finset MulAction
noncomputable section

/-- The 24th power fixes each of at most four objects. -/
theorem pow24_smul {G Y : Type*} [Group G] [MulAction G Y] [Finite Y] (h : Nat.card Y ≤ 4) (g : G) (y : Y) :
    (g^24) • y=y := by
  let f := MulAction.toPermHom G Y
  have dvd : Nat.card (Equiv.Perm Y) ∣ 24 := by
    rw [Nat.card_perm]
    exact Nat.factorial_dvd_factorial h
  have pow : f g ^ 24 = 1 := by
    obtain ⟨k,hk⟩ := (orderOf_dvd_natCard (f g)).trans dvd
    rw [hk,pow_mul,pow_orderOf_eq_one,one_pow]
  exact Equiv.congr_fun ((map_pow f g 24).trans pow) y

/-- If every translation has a weight-preserving lift, the weighted sum
factors into the original total weight and the mean on the quotient. -/
theorem weighted_quotient {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (W : G → ℝ) (V : H → ℝ)
    (lifts : ∀ q : H, ∃ h : G, f h=q ∧ ∀ g, W (h*g)=W g) :
    (Fintype.card H:ℝ)*(∑ g, W g*V (f g))=(∑ g,W g)*(∑ q,V q) := by
  classical
  have same (q : H) : (∑ g, W g*V (f g))=∑ g, W g*V (q*f g) := by
    obtain ⟨h,hq,hw⟩ := lifts q
    rw [←Equiv.sum_comp (Equiv.mulLeft h) (fun g => W g*V (f g))]
    apply sum_congr rfl
    intro g _
    change W (h*g)*V (f (h*g))=_
    rw [hw,map_mul,hq]
  calc
    _ = ∑ _q : H, ∑ g, W g*V (f g) := by simp
    _ = ∑ q : H, ∑ g, W g*V (q*f g) := sum_congr rfl (fun q _ => same q)
    _ = ∑ g, W g*(∑ q, V q) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      rw [←mul_sum]
      exact congrArg (W g * ·) (Equiv.sum_comp (Equiv.mulRight (f g)) V)
    _ = _ := (sum_mul ..).symm

#print axioms pow24_smul
#print axioms weighted_quotient
end
end Arxiv.«2211.10788».QuinticJointLaw
