import Green33ReflectionExcessLimit
import Green33BipartiteMoments

/-! Difference energy in the same unrestricted excess window. -/
namespace Green33PolynomialReflection
open Finset Filter Green33ReflectionRigidity Green33TranslateOverlap Green33Multiplicity Green33BipartiteEnergy
open scoped Pointwise Topology
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

private theorem polynomial_identity (A : Finset G) :
    (∑ t,((reps A t:ℝ)-1)*(reps A t-2:ℝ))=
      2*(A.card:ℝ)^2-4*A.card-2*Fintype.card G+4+variance A := by
  have m : (∑ t,(reps A t:ℝ))=(A.card:ℝ)^2 := by
    exact_mod_cast (by simpa only [mixed,reps,pow_two] using mixed_mass A A : (∑ t,reps A t)=A.card^2)
  have pt (r : ℝ) : (r-1)*(r-2)=r^2-3*r+2 := by ring
  simp only [pt,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,m,variance_eq]
  ring

theorem variance_scale (A : Finset G) (ne : A.Nonempty) {u : ℝ} (one : 1≤u)
    (size : (sumExcess A:ℝ)≤u^6) (room : 6*u^5≤A.card) :
    variance A≤4*((univ\(A+A)).card:ℝ)+5*(A.card:ℝ)+8*(A.card:ℝ)*u^5 := by
  let k := (A.card:ℝ)
  let h := ((univ\(A+A)).card:ℝ)
  let D := (intersectionCap A:ℝ)
  let B := D*u^2
  let R := k/u
  let H := (∑ s∈high A R,(reps A s:ℝ))
  have kp : 0<k := by dsimp only [k];exact_mod_cast card_pos.mpr ne
  have up : 0<u := by linarith
  have bn : 0≤B := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have bp : B≤3*u^5 := by
    dsimp only [B,D]
    nlinarith only [mul_le_mul_of_nonneg_right (cap_le A one size) (sq_nonneg u)]
  change 6*u^5≤k at room
  have cut : 0<k-B := by linarith
  have mass := high_mass A ne u up
  change (k-B)*H≤k^2 at mass
  have hb : H≤k+2*B := by
    apply le_of_mul_le_mul_left (show (k-B)*H≤(k-B)*(k+2*B) by
      nlinarith only [mass,mul_nonneg bn (show 0≤k-2*B by linarith)]) cut
  have pk : (peak A:ℝ)≤k := by
    dsimp only [k];exact_mod_cast (Finset.sup_le (s:=univ) fun s _ => (card_reflectedPart A s).symm.le.trans (card_filter_le ..))
  have hp : 0≤H := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have heavy : (peak A:ℝ)*H≤k^2+6*k*u^5 := by
    nlinarith only [mul_le_mul_of_nonneg_right pk hp,mul_le_mul_of_nonneg_left hb kp.le,
      mul_le_mul_of_nonneg_left bp kp.le]
  have tb : (tail A:ℝ)≤2*(sumExcess A:ℝ) := by exact_mod_cast tail_le_excess A
  have light : R*(tail A:ℝ)≤2*k*u^5 := by
    dsimp only [R]
    rw [div_mul_eq_mul_div,div_le_iff₀ up]
    nlinarith only [mul_le_mul_of_nonneg_left (tb.trans (mul_le_mul_of_nonneg_left size (by norm_num))) kp.le]
  have big := polynomial_upper A R (div_nonneg kp.le up.le)
  rw [polynomial_identity] at big
  change 2*k^2-4*k-2*(Fintype.card G:ℝ)+4+variance A≤2*h+R*(tail A:ℝ)+(peak A:ℝ)*H at big
  have holes : h+((A+A).card:ℝ)=Fintype.card G := by
    dsimp only [h];exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ (A+A)) |>.trans card_univ)
  have pairs : 2*((A+A).card:ℝ)≤k^2+k := by
    dsimp only [k];exact_mod_cast ((Nat.le_add_left ..).trans (tail_charge A))
  change variance A≤4*h+5*k+8*k*u^5
  linarith only [big,heavy,light,holes,pairs]

#print axioms variance_scale
end Green33PolynomialReflection
