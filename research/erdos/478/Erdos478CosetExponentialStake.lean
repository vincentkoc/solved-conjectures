import Erdos478QuadraticGapMajorant
import Erdos478ConditionalFixedHits

/-! Conditional exponential factors for adaptive observations. The factor is
one at stake one, which allows a predictable rule to skip a length. -/

namespace Erdos478.StoppedGaps
open FrobeniusCounts GapTail
noncomputable section

def ticket (z : ℝ) (n : ℕ) : ℝ := z^n / base z

theorem base_positive (z : ℝ) : 0 < base z := by
  unfold base
  positivity

theorem ticket_nonnegative {z : ℝ} (hz : 0≤z) (n : ℕ) : 0≤ticket z n :=
  div_nonneg (pow_nonneg hz _) (base_positive z).le

theorem ticket_skip (n : ℕ) : ticket 1 n=1 := by norm_num [ticket,base]

theorem ticket_mean {I : Type*} [Fintype I] [Nonempty I] (X : I → ℕ)
    (one : uniform I (fun i => (X i : ℝ))=1)
    (two : uniform I (fun i => (X i : ℝ)^2)=2) {z : ℝ} (lo : 0≤z) (hi : z≤1) :
    uniform I (fun i => ticket z (X i)) ≤ 1 := by
  let L := -(1-z)-(1-z)^2/2
  let Q := (1-z)^2/2
  have polynomial : (fun i => major z (X i)) =
      (fun _ : I => (1:ℝ)) + L • (fun i => (X i:ℝ)) + Q • (fun i => (X i:ℝ)^2) := rfl
  have majorMean : uniform I (fun i => major z (X i))=base z := by
    rw [polynomial,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,uniform_one,one,two]
    dsimp [L,Q,base]
    ring
  have bound := (uniform_mono (G:=I) fun i => major_lower lo hi (X i)).trans_eq majorMean
  have scaling : (fun i => ticket z (X i)) = (base z)⁻¹ • (fun i => z^(X i)) := by
    funext i
    simp only [ticket,div_eq_inv_mul,Pi.smul_apply,smul_eq_mul]
  rw [scaling,map_smul,smul_eq_mul]
  calc
    (base z)⁻¹ * uniform I (fun i => z^(X i)) ≤ (base z)⁻¹ * base z :=
      mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr (base_positive z).le)
    _ = 1 := inv_mul_cancel₀ (base_positive z).ne'

/-- Both the wealth and the chosen stake may depend on the observed coset. -/
theorem conditional_ticket {G Y : Type*} [Group G] [Fintype G] [Fintype Y] [Nontrivial Y]
    [MulAction G Y] (N : Subgroup G) [Fintype N]
    (pairs : ∀ a b c d : Y, (a=b ↔ c=d) → ∃ n : N, n.val • a=c ∧ n.val • b=d)
    (w z : G → ℝ) (wn : ∀ g, 0≤w g) (lo : ∀ g, 0≤z g) (hi : ∀ g, z g≤1)
    (ws : ∀ (n : N) g, w (n.val*g)=w g) (zs : ∀ (n : N) g, z (n.val*g)=z g) :
    uniform G (fun g => w g * ticket (z g) (fixedCount Y g)) ≤ uniform G w := by
  rw [← coset_average N (fun g => w g * ticket (z g) (fixedCount Y g))]
  apply uniform_mono
  intro g
  simp_rw [ws,zs]
  change uniform N (w g • (fun n : N => ticket (z g) (fixedCount Y (n.val*g)))) ≤ _
  rw [map_smul,smul_eq_mul]
  obtain ⟨first,second⟩ := pair_coset_moments N pairs g
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (ticket_mean (fun n : N => fixedCount Y (n.val*g)) first second (lo g) (hi g)) (wn g)

#print axioms ticket
#print axioms base_positive
#print axioms ticket_nonnegative
#print axioms ticket_skip
#print axioms ticket_mean
#print axioms conditional_ticket
end
end Erdos478.StoppedGaps
