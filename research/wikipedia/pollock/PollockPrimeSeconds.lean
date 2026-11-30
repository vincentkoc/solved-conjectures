import PollockSmoothPairs

/-! Smooth representations for the integral polynomial on the index class 5 modulo 6. -/
namespace PollocksConjecture.LocalPairs

open Finset

def scaled {R : Type*} [Ring R] (x : R) := 36*x^3-x

def slope {R : Type*} [Ring R] (x : R) := 108*x^2-1

noncomputable def primeSeconds (p : ℕ) [Fact p.Prime] (t : ZMod p) : Finset (ZMod p) := by
  classical
  exact univ.filter fun y => ∃ x, scaled x+scaled y=t ∧ slope x≠0

private theorem scaled_identity {F : Type*} [Field F] (x : F) :
    6*scaled x=cubic (6*x) := by unfold scaled cubic; ring

private theorem slope_identity {F : Type*} [Field F] (x : F) :
    slope x=3*(6*x)^2-1 := by unfold slope; ring

theorem prime_seconds_lower (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    p ≤ 3*(primeSeconds p t).card+2 ∧ p ≤ 5*(primeSeconds p t).card := by
  classical
  by_cases six : (6 : ZMod p)=0
  · have h36 : (36 : ZMod p)=0 := by linear_combination 6*six
    have h108 : (108 : ZMod p)=0 := by linear_combination 18*six
    have allY : primeSeconds p t=univ := by
      apply eq_univ_of_forall
      intro y
      refine mem_filter.mpr ⟨mem_univ _, -t-y,?_,?_⟩
      · simp [scaled,h36]
      · simp [slope,h108]
    simp only [allY,card_univ,ZMod.card]
    omega
  · have three : (3 : ZMod p)≠0 := fun h => six (by linear_combination 2*h)
    have incl : (smoothSeconds (6*t)).image (·/6) ⊆ primeSeconds p t := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,reg⟩ := (mem_filter.mp hy).2
      have scale (v : ZMod p) : 6*(v/6)=v := by field_simp
      refine mem_filter.mpr ⟨mem_univ _,x/6,?_,?_⟩
      · apply mul_left_cancel₀ six
        rw [mul_add,scaled_identity,scaled_identity,scale,scale]
        exact hx
      · rw [slope_identity,scale]
        exact sub_ne_zero.mpr reg
    have count := card_le_card incl
    rw [card_image_of_injective _ (fun u v h => (div_left_inj' six).mp h)] at count
    have bound := smooth_seconds_lower three (6*t)
    rw [ZMod.card] at bound
    have size : 3 ≤ p := by
      have prim := (Fact.out : p.Prime)
      have two := prim.two_le
      by_contra! small
      have eq : p=2 := by omega
      apply six
      exact (ZMod.natCast_eq_zero_iff 6 p).mpr (by rw [eq]; decide)
    omega

#print axioms PollocksConjecture.LocalPairs.prime_seconds_lower

end PollocksConjecture.LocalPairs
