import Green33ForcedMixedOvercoverage
import Green33FiveCyclicComplements
import Green33ParitySlideCoordinates

/-! An explicit tenth-power order bound for three consecutive classes modulo five. -/

namespace Green33ComplementEnergy

open Finset Filter Green33MixedKernel Green33DiagonalLift
open scoped Pointwise Classical Topology

theorem cyclic_costs (n : ℕ+) (B C : Finset (ZMod n)) (BB : B+B=univ) (BC : B+C=univ)
    (t u : ℝ) (ht : 1 ≤ t) (hu : 1 ≤ u)
    (basis : (B.card:ℝ)^2+B.card-2*n.val ≤ t*B.card)
    (cover : (B.card:ℝ)*C.card-n.val ≤ u*B.card) :
    (B.card:ℝ) ≤ 65536*max (3*t^4) (t^2*u^3) := by
  have fiber (z : ZMod n) : (univ.filter (fun y : ZMod n => y+y=z)).card ≤ 2 := by
    simpa using Green33ParitySlides.double_bad (v:=n) ({z}:Finset (ZMod n))
  have bound := two_costs B C BB BC 2 fiber t u ht hu
    (by simpa only [ZMod.card] using basis) (by simpa only [ZMod.card] using cover)
  norm_num at bound
  exact bound

theorem cyclic_forced_overcoverage (n : ℕ+) (B C : Finset (ZMod n))
    (BB : B+B=univ) (BC : B+C=univ) (t : ℝ) (ht : 1 ≤ t)
    (basis : (B.card:ℝ)^2+B.card-2*n.val ≤ t*B.card) (large : 196608*t^4 < B.card) :
    (B.card:ℝ)^4 ≤ 65536*t^2*((B.card:ℝ)*C.card-n.val)^3 := by
  have fiber (z : ZMod n) : (univ.filter (fun y : ZMod n => y+y=z)).card ≤ 2 := by
    simpa using Green33ParitySlides.double_bad (v:=n) ({z}:Finset (ZMod n))
  have threshold : 65536*(((2:ℕ):ℝ)+1)*t^4 < B.card := by norm_num; exact large
  simpa only [ZMod.card] using forced_overcoverage B C BB BC 2 fiber t ht
    (by simpa only [ZMod.card] using basis) (by rwa [← mul_assoc])

private theorem supported_costs {b c x h : ℝ} (bp : 1 ≤ b) (xp : 0 ≤ x) (hh : 0 ≤ h)
    (order : x^2 ≤ b^2+2) (cover : x^2 ≤ 2*b*c) (budget : 2*b+c ≤ 5*x/2+h) :
    b^2+b-x^2 ≤ (1+4*h/3)*b ∧ b*c-x^2/2 ≤ (h+2)*b := by
  have bpos : 0 < b := by linarith
  have xsmall : x ≤ b+1 := by
    apply (sq_le_sq₀ xp (by linarith)).mp
    nlinarith only [bp,order]
  have tangent : 2*x ≤ b+2*c := by
    apply le_of_mul_le_mul_left (a:=b) _ bpos
    nlinarith only [sq_nonneg (b-x),cover]
  have margin : 3*(b-x) ≤ 2*h := by linarith
  constructor
  · rcases le_total b x with lo|hi
    · have := pow_le_pow_left₀ bpos.le lo 2
      nlinarith only [this,mul_nonneg hh bpos.le]
    · have charge := mul_le_mul_of_nonneg_right margin (by linarith : 0 ≤ b+x)
      nlinarith only [charge,mul_nonneg hh (sub_nonneg.mpr hi)]
  · have tail : c+b/2-x ≤ h+2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right tail bpos.le,sq_nonneg (x-b)]

theorem five_class_tenth_power (n : ℕ+) (A : Finset (ZMod (5*n.val)))
    (full : A+A=univ) (support : ∀ a∈A,reduction 5 n a∈fiveLabels)
    (h : ℝ) (hh : 0 ≤ h) (budget : (A.card:ℝ) ≤ 5*Real.sqrt (2*n.val)/2+h) :
    2*(n.val:ℝ) ≤ (65536*max (3*(1+4*h/3)^4) ((1+4*h/3)^2*(h+2)^3))^2+2 := by
  obtain ⟨B,C,BB,BC,sz⟩ := (cyclic_five_budget n A.card).mp ⟨A,full,support,le_rfl⟩
  have mix := card_add_le (s:=B) (t:=C)
  rw [BC,card_univ,ZMod.card] at mix
  have order := Green33ReflectionRigidity.order_bound B BB
  rw [ZMod.card] at order
  have bp : 1 ≤ B.card := by
    obtain ⟨x,hx,_,_,_⟩ := mem_add.mp (show (0:ZMod n)∈B+B from BB ▸ mem_univ _)
    exact card_pos.mpr ⟨x,hx⟩
  let x := Real.sqrt (2*(n.val:ℝ))
  have xs : x^2 = 2*(n.val:ℝ) := Real.sq_sqrt (by positivity)
  have mixR : (n.val:ℝ) ≤ B.card*C.card := by exact_mod_cast mix
  have ordR : 2*(n.val:ℝ) ≤ (B.card:ℝ)^2+2 := by exact_mod_cast order
  have szR : 2*(B.card:ℝ)+C.card ≤ A.card := by exact_mod_cast sz
  obtain ⟨basis,cover⟩ := supported_costs (b := (B.card:ℝ)) (c := (C.card:ℝ)) (x := x)
    (by exact_mod_cast bp) (Real.sqrt_nonneg _) hh (xs.trans_le ordR)
    (by nlinarith only [xs,mixR]) (szR.trans budget)
  have main := cyclic_costs n B C BB BC (1+4*h/3) (h+2) (by linarith) (by linarith)
    (by linarith only [basis,xs]) (by linarith only [cover,xs])
  exact ordR.trans (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) main 2) le_rfl)

#print axioms cyclic_costs
#print axioms cyclic_forced_overcoverage
#print axioms five_class_tenth_power
end Green33ComplementEnergy
