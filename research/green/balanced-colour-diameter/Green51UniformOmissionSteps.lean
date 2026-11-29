import Green51RelativeAvoidanceSteps
import Green51UniformOmissionAllowance

/-! # Uniform step bound for the probability of repeated missing directions -/

open scoped Pointwise

open Finset Real Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V]

theorem omission_at_most_one (A T : Finset V) {j : ℕ} (fits : j ≤ A.card) : omission_rate A T j ≤ 1 := by
  have bp : 0<(A.card.choose j:ℝ) := by exact_mod_cast Nat.choose_pos fits
  apply (div_le_one bp).mpr
  exact_mod_cast (show (avoiding A T j).card ≤ A.card.choose j from (card_filter_le ..).trans_eq (card_powersetCard ..))

theorem avoidance_upper_step (A T : Finset V) (nz : 0∉T) {k j : ℕ} (room : (T.card+1)*k < A.card)
    (two : 2 ≤ j) (fits : j ≤ k) :
    let N : ℝ := Fintype.card V
    let r : ℝ := T.card
    let a : ℝ := A.card
    let D := a-(r+1)*k
    omission_rate A T (j+1) ≤ omission_rate A T j * exp (-r*j/N+collision_allowance N a r k D) := by
  intro N r a D
  have jk : j<A.card := fits.trans_lt ((Nat.le_mul_of_pos_left k (Nat.succ_pos T.card)).trans_lt room)
  have pos : 0 < (a-j) := sub_pos.mpr (by dsimp [a];exact_mod_cast jk)
  have bp : 0 < (A.card.choose j:ℝ) := by exact_mod_cast Nat.choose_pos jk.le
  have next : 0 < (A.card.choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos jk
  have bin := (Nat.cast_inj (R:=ℝ)).mpr (Nat.choose_succ_right_eq A.card j)
  push_cast [Nat.cast_sub jk.le] at bin
  have pop := relative_count_step A T nz room two fits
  let E := r*(N-a)*j/D+r^2*N*j^2/D^2
  have raw := normalized_step (E:=E) (a:=((avoiding A T j).card:ℝ)) (b:=((avoiding A T (j+1)).card:ℝ)) (r:=r) pos (by positivity : (0:ℝ)<j+1) bp next bin
    (by change _ ≤ (avoiding A T j).card*(a-j-r*j+E);dsimp only [E];convert pop using 1 <;> ring)
  have dp : 0 < D := by dsimp [D,a,r];apply sub_pos.mpr;exact_mod_cast room
  have ar : a ≤ N := by dsimp only [a,N];exact_mod_cast card_le_univ A
  have space : D ≤ a-j := by
    dsimp only [D,r];apply sub_le_sub_left
    exact_mod_cast (fits.trans (Nat.le_mul_of_pos_left k (Nat.succ_pos T.card)))
  have hN : 0<N := (show 0<a by dsimp [a];exact_mod_cast (show 0<A.card by omega)).trans_le ar
  have bound := envelope_step (r:=r) hN ar (Nat.cast_nonneg T.card) (Nat.cast_nonneg (α:=ℝ) j)
    (show (j:ℝ)≤k by exact_mod_cast fits) dp space
  apply raw.trans
  apply mul_le_mul_of_nonneg_left bound
  positivity

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.omission_at_most_one
#print axioms Green51BalancedOmissions.avoidance_upper_step
