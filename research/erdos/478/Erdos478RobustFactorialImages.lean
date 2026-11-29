import Erdos478RetainedProductCapacity
import Erdos478PositiveIndexLoss
import Erdos478SeparatedEndTransitions

/-! # Robust factorial-image estimates on the positive index set of Erdős 478 -/
namespace Erdos478.RetainedFactorials
open Finset Filter Real
open Arxiv.«2501.03234».ThetaReciprocalCutoff (discrepancy)
variable {p : ℕ} [Fact p.Prime]

/-- Deleting t positive indices costs at most 120t in the joint discrepancy inequality. -/
theorem erased_discrepancy (odd : p%2=1) (J : Finset ℕ) :
    25*(p:ℝ) ≤ 12*((residueImage p J).card:ℝ)^2+85+10*discrepancy p+
      120*((Ico 1 p \ J).card:ℝ) := by
  let U := positiveLift p J
  let C := interior p U
  have b := retained_discrepancy odd (interior_domain p U) (interior_closed p U)
  have a : image p C⊆image p J :=
    (image_subset_image (interior_subset p U)).trans (lift_image J)
  have sz : ((image p C).card:ℝ) ≤ ((residueImage p J).card:ℝ) := by
    rw [residueImage_card]
    exact_mod_cast card_le_card a
  have cost : ((lost p C).card:ℝ) ≤ 4*((Ico 1 p \ J).card:ℝ) := by
    have d := double_loss (p:=p) U
    have g := positive_loss (p:=p) J
    change (lost p C).card ≤ 2*(lost p U).card at d
    change (lost p U).card ≤ _ at g
    exact_mod_cast (show (lost p C).card ≤ 4*(Ico 1 p \ J).card by omega)
  change 25*(p:ℝ) ≤ 12*((image p C).card:ℝ)^2+85+10*discrepancy p+30*(lost p C).card at b
  nlinarith only [b,cost,(sq_le_sq₀ (by positivity) (by positivity)).mpr sz]

/-- Uniform over every deletion pattern at every sufficiently large prime. -/
theorem robust_factorial_images (c δ : ℝ) (hc : 0≤c) (gap : 12*c^2+120*δ<25) :
    ∀ᶠ p : ℕ in atTop ⊓ principal {p : ℕ | p.Prime}, ∀ J⊆Ico 1 p,
      ((Ico 1 p \ J).card:ℝ) ≤ δ*p → c*sqrt p ≤ ((residueImage p J).card:ℝ) := by
  let ε := (25-12*c^2-120*δ)/12
  have pos : 0<ε := by dsimp [ε];linarith
  rw [eventually_inf_principal]
  filter_upwards [ParityProducts.relative_discrepancy ε pos,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (85/ε),
    eventually_ge_atTop (3:ℕ)] with p err big hp prime
  have pr : p.Prime := prime
  let : Fact p.Prime := ⟨pr⟩
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have pp : (0:ℝ)<p := by positivity
  have slack : 85≤ε*p := by simpa [mul_comm] using (div_le_iff₀ pos).mp big
  have eq : 25*(p:ℝ)=12*c^2*p+120*δ*p+12*ε*p := by dsimp [ε];ring
  intro J _ loss
  by_contra! small
  have sq := (sq_le_sq₀ (by positivity : 0≤((residueImage p J).card:ℝ)) (mul_nonneg hc (sqrt_nonneg _))).mpr small.le
  rw [mul_pow,sq_sqrt pp.le] at sq
  nlinarith only [erased_discrepancy odd J,err,slack,loss,sq,eq,mul_pos pos pp]

/-- A bound on the number of indices, counted with multiplicity, outside a small residue set. -/
theorem escape_small_sets (c δ : ℝ) (hc : 0≤c) (gap : 12*c^2+120*δ<25) :
    ∀ᶠ p : ℕ in atTop ⊓ principal {p : ℕ | p.Prime}, ∀ R : Finset ℕ,
      (R.card:ℝ)<c*sqrt p → δ*p<(((Ico 1 p).filter fun i => i.factorial%p∉R).card:ℝ) := by
  filter_upwards [robust_factorial_images c δ hc gap] with p h R size
  let J := (Ico 1 p).filter fun i => i.factorial%p∈R
  have eq : Ico 1 p \ J=(Ico 1 p).filter fun i => i.factorial%p∉R := by ext i;simp [J];tauto
  have sub : residueImage p J⊆R := by intro x hx;obtain ⟨i,hi,rfl⟩ := mem_image.mp hx;exact (mem_filter.mp hi).2
  by_contra! low
  rw [←eq] at low
  exact (not_le_of_gt size) ((h J (filter_subset ..) low).trans (by exact_mod_cast card_le_card sub))

#print axioms erased_discrepancy
#print axioms robust_factorial_images
#print axioms escape_small_sets
end Erdos478.RetainedFactorials
