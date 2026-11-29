import Erdos478GeometricLabelBudget

/-! # Splitting geometric mass uniformly over each occupied cell -/
namespace Erdos478.WeightedInformation.Law
open Finset Real
noncomputable section

variable {X : Type*} (P : Law X) (tag : X → Label)

def cell (z : Label) := P.support.filter fun x => tag x=z

theorem cell_pos {x : X} (hx : x∈P.support) : 0<(P.cell tag (tag x)).card :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩

def reference (r : ℝ) (x : X) : ℝ :=
  code r (tag x) / (P.cell tag (tag x)).card

theorem reference_sum {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∑ x∈P.support,P.reference tag r x≤1 := by
  have per (z : Label) (hz : z∈P.support.image tag) :
      ∑ x∈P.cell tag z,P.reference tag r x=code r z := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have cp : (0:ℝ)<(P.cell tag (tag v)).card := by exact_mod_cast P.cell_pos tag hv
    calc
      _ = ∑ _x∈P.cell tag (tag v),code r (tag v)/(P.cell tag (tag v)).card :=
        sum_congr rfl fun x hx => by rw [reference,(mem_filter.mp hx).2]
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul]
        field_simp
  have partition := sum_fiberwise_of_maps_to (t:=P.support.image tag)
    (fun x (hx : x∈P.support) => mem_image_of_mem tag hx) (P.reference tag r)
  change ∑ z∈P.support.image tag, ∑ x∈P.cell tag z,P.reference tag r x = _ at partition
  rw [←partition,sum_congr rfl per]
  exact code_sum hr hr' _

def levelSum (z : Label) : ℝ := (z.1:ℝ)+z.2.1+z.2.2

theorem reference_cost {r : ℝ} (hr : 0<r) (hr' : r<1) {x : X} (hx : x∈P.support) :
    -log (P.reference tag r x) = log (P.cell tag (tag x)).card -
      3*log (1-r) - log r * levelSum (tag x) := by
  have cp : (0:ℝ)<(P.cell tag (tag x)).card := by exact_mod_cast P.cell_pos tag hx
  rw [reference,log_div (code_pos hr hr' _).ne' cp.ne']
  have gl (k : ℕ) : log (geometric r k)=log (1-r)+(k:ℝ)*log r := by
    rw [geometric,log_mul (sub_pos.mpr hr').ne' (pow_pos hr k).ne',log_pow]
  rw [code,log_mul (geometric_pos hr hr' _).ne'
    (mul_pos (geometric_pos hr hr' _) (geometric_pos hr hr' _)).ne',
    log_mul (geometric_pos hr hr' _).ne' (geometric_pos hr hr' _).ne']
  simp only [gl,levelSum]
  ring

theorem entropy_coding {r : ℝ} (hr : 0<r) (hr' : r<1) :
    P.sourceEntropy≤P.mean (fun x => log (P.cell tag (tag x)).card -
      3*log (1-r) - log r * levelSum (tag x)) := by
  refine (P.subprobability_bound (P.reference tag r) ?_ (P.reference_sum tag hr hr')).trans ?_
  · intro x hx
    exact div_pos (code_pos hr hr' _) (by exact_mod_cast P.cell_pos tag hx)
  · exact P.mean_mono fun x hx => (P.reference_cost tag hr hr' hx).le

#print axioms entropy_coding
end
end Erdos478.WeightedInformation.Law
