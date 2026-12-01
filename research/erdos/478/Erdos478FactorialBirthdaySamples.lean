import Erdos478FiniteBirthdayTail
import Mathlib.Order.Interval.Finset.Nat

/-! Collision-free sampling means pairwise different actual factorial
residues with both indices in the pinned positive interval. -/
namespace Erdos478.BirthdayBounds
open Finset
open scoped Classical

noncomputable def factorialSurvival (p h : ℕ) : ℝ :=
  survival (Ico 1 p) (fun j ↦ j.factorial%p) h

theorem factorial_survival_definition (p h : ℕ) : factorialSurvival p h=
    (((Ico 1 p).powersetCard h).filter fun J : Finset ℕ ↦ ∀ i∈J,∀ j∈J,
      i.factorial%p=j.factorial%p → i=j).card/((p-1).choose h : ℝ) := by
  unfold factorialSurvival survival collisionFree
  rw [Nat.card_Ico]
  congr 3
  ext J
  simp only [mem_filter]
  apply and_congr_right
  intro _
  exact ⟨fun hf i hi j hj eq ↦ hf hi hj eq,fun hf i hi j hj eq ↦ hf i hi j hj eq⟩

theorem factorial_birthday_tail {p d h : ℕ} (two : 2≤h) (fits : h≤p-1)
    (room : 2*d≤p-1) (deficit : ((Ico 1 p).image (fun j ↦ j.factorial%p)).card+d≤p-1) :
    factorialSurvival p h≤Real.exp (-(d:ℝ)*((h:ℝ)*(h-1))/(((p-1:ℕ):ℝ)*(((p-1:ℕ):ℝ)-1))) := by
  simpa only [factorialSurvival,Nat.card_Ico] using exponential_survival (Ico 1 p) (fun j ↦ j.factorial%p)
    (d:=d) (by simpa only [Nat.card_Ico] using room) (by simpa only [Nat.card_Ico] using deficit)
    two (by simpa only [Nat.card_Ico] using fits)

theorem birthday_scale {p d h : ℕ} {t : ℝ} (pd : 0<d) (nn : 0≤t) (two : 2≤h) (fits : h≤p-1)
    (room : 2*d≤p-1) (deficit : ((Ico 1 p).image (fun j ↦ j.factorial%p)).card+d≤p-1)
    (large : t*((p-1:ℕ):ℝ)/Real.sqrt d≤(h:ℝ)-1) :
    factorialSurvival p h≤Real.exp (-t^2) := by
  let N : ℝ := ((p-1:ℕ):ℝ)
  have dpos : (0:ℝ)<d := by exact_mod_cast pd
  have root := Real.sqrt_pos.mpr dpos
  have ht : (2:ℝ)≤h := by exact_mod_cast two
  have pn : (h:ℝ)≤N := by dsimp [N];exact_mod_cast fits
  have hit : t*N≤((h:ℝ)-1)*Real.sqrt d := (div_le_iff₀ root).mp large
  have sq := mul_self_le_mul_self (mul_nonneg nn (by dsimp [N];positivity)) hit
  have r2 := Real.mul_self_sqrt dpos.le
  have sq' : t^2*N^2≤((h:ℝ)-1)^2*d := by
    calc _=(t*N)*(t*N) := by ring
         _≤_ := sq
         _=((h:ℝ)-1)^2*((Real.sqrt d)*(Real.sqrt d)) := by ring
         _=_ := by rw [r2]
  have den : 0<N*(N-1) := mul_pos (by linarith) (by linarith)
  refine (factorial_birthday_tail two fits room deficit).trans (Real.exp_le_exp.mpr ?_)
  apply (div_le_iff₀ den).mpr
  have adj : ((h:ℝ)-1)^2*d≤d*((h:ℝ)*(h-1)) := by nlinarith [mul_nonneg dpos.le (show 0≤(h:ℝ)-1 by linarith)]
  nlinarith [sq'.trans adj,mul_nonneg (sq_nonneg t) (show 0≤N by linarith)]

#print axioms factorialSurvival
#print axioms factorial_survival_definition
#print axioms factorial_birthday_tail
#print axioms birthday_scale
end Erdos478.BirthdayBounds
