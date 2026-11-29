import Green33ReflectionHighMoment

/-! Quantitative concentration of reflections in a finite almost-basis. -/
namespace Green33PolynomialReflection
open Finset Green33ReflectionRigidity Green33TranslateOverlap Green33TailEnergy Green33Multiplicity
open Green33BipartiteEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem tail_le_excess (A : Finset G) : tail A ≤ 2*sumExcess A := by
  have pair : 2*(A.card+1).choose 2=A.card^2+A.card := by
    apply Nat.cast_injective (R:=ℝ)
    push_cast [Nat.cast_choose_two]
    ring
  have b := tail_charge A
  unfold sumExcess
  omega

private theorem mass_times {k u m D H : ℝ} (kp : 0<k) (up : 0≤u) (mp : 0≤m) (dp : 0≤D)
    (hp : 0≤H) (density : k*m≤u*H) (incidence : H^2≤k*(H+m^2*D)) :
    (k-D*u^2)*H≤k^2 := by
  by_cases hz : H=0
  · simp [hz,sq_nonneg]
  have square : (k*m)^2≤(u*H)^2 := sq_le_sq' (by nlinarith only [mul_nonneg kp.le mp,mul_nonneg up hp]) density
  have pay := mul_le_mul_of_nonneg_right square dp
  have b := mul_le_mul_of_nonneg_left incidence kp.le
  apply le_of_mul_le_mul_right (a:=H) ?_ (lt_of_le_of_ne hp (Ne.symm hz))
  nlinarith only [pay,b]

private theorem remove_mass {k P H B F : ℝ} (kp : 1≤k) (pp : 0≤P) (bp : 0≤B) (fp : 0≤F)
    (hi : (k-B)*H≤k^2) (floor : (k-1)*(k-2)≤F+P*H) :
    k*(k-P)≤3*k+F+k*B := by
  by_cases bk : B≤k
  · let L := (k-1)*(k-2)-F
    have l : L≤P*H := by dsimp only [L];linarith
    have small : L≤k^2 := by dsimp only [L];nlinarith
    have cut := (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr bk)).trans
      (show (k-B)*(P*H)≤P*k^2 by nlinarith only [mul_le_mul_of_nonneg_left hi pp])
    have pay := mul_le_mul_of_nonneg_left small bp
    have bound : L≤P*k+B*k := by
      exact le_of_mul_le_mul_left (show k*L≤k*(P*k+B*k) by nlinarith only [cut,pay]) (by linarith : 0<k)
    dsimp only [L] at bound
    linarith
  · nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge bk) (by linarith : 0≤k),
      mul_nonneg (by linarith : 0≤k) pp,fp,kp]

theorem high_mass (A : Finset G) (ne : A.Nonempty) (u : ℝ) (up : 0<u) :
    ((A.card:ℝ)-(intersectionCap A:ℝ)*u^2)*(∑ s∈high A ((A.card:ℝ)/u),(reps A s:ℝ))≤(A.card:ℝ)^2 := by
  let k := (A.card:ℝ)
  let R := k/u
  let C := high A R
  let H := ∑ s∈C,(reps A s:ℝ)
  let m := (C.card:ℝ)
  let D := (intersectionCap A:ℝ)
  have kp : 1≤k := by dsimp only [k];exact_mod_cast card_pos.mpr ne
  have hz : 0≤H := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have rp : 0≤R := div_nonneg (by linarith) up.le
  have cap : R*m≤H := by
    calc
      _ = ∑ _s∈C,R := by simp [m,mul_comm]
      _ ≤ _ := sum_le_sum (fun s hs => (mem_filter.mp hs).2.2.le)
  have den : k*m≤u*H := by
    dsimp only [R] at cap
    rw [mul_comm u H]
    apply (div_le_iff₀ up).mp
    simpa only [div_mul_eq_mul_div] using cap
  have inc : H^2≤k*(H+m^2*D) := by
    dsimp only [H,k,m,D]
    exact_mod_cast reflection_incidence A C
  exact mass_times (show 0<k by linarith) up.le (Nat.cast_nonneg C.card)
    (Nat.cast_nonneg (intersectionCap A)) hz den inc

/-- For any positive scale u, the heavy-center loss is paid for by D u²
and the light-center loss by twice the excess divided by u. -/
theorem tradeoff (A : Finset G) (ne : A.Nonempty) (u : ℝ) (up : 0<u) :
    (A.card:ℝ)*((A.card:ℝ)-peak A) ≤ 3*A.card+2*((univ\(A+A)).card:ℝ)+
      (A.card:ℝ)/u*(2*sumExcess A:ℝ)+(A.card:ℝ)*intersectionCap A*u^2 := by
  let k := (A.card:ℝ)
  let R := k/u
  let C := high A R
  let H := ∑ s∈C,(reps A s:ℝ)
  let m := (C.card:ℝ)
  let D := (intersectionCap A:ℝ)
  let h := ((univ\(A+A)).card:ℝ)
  have kp : 1≤k := by dsimp only [k];exact_mod_cast card_pos.mpr ne
  have rp : 0≤R := div_nonneg (by linarith) up.le
  have hi := high_mass A ne u up
  change (k-D*u^2)*H≤k^2 at hi
  have tailBound : (tail A:ℝ)≤2*sumExcess A := by exact_mod_cast tail_le_excess A
  have f := high_moment A R rp
  change (k-1)*(k-2)≤2*h+R*(tail A:ℝ)+(peak A:ℝ)*H at f
  have F : (k-1)*(k-2)≤(2*h+R*(2*sumExcess A:ℝ))+(peak A:ℝ)*H := by
    linarith only [f,mul_le_mul_of_nonneg_left tailBound rp]
  have b := remove_mass kp (Nat.cast_nonneg (peak A)) (mul_nonneg (Nat.cast_nonneg (intersectionCap A)) (sq_nonneg u))
    (show 0≤2*h+R*(2*sumExcess A:ℝ) by dsimp only [h];positivity) hi F
  change k*(k-peak A)≤3*k+2*h+R*(2*sumExcess A:ℝ)+k*D*u^2
  linarith only [b]

#print axioms tail_le_excess
#print axioms high_mass
#print axioms tradeoff
end Green33PolynomialReflection
