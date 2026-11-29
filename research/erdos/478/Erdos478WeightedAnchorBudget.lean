import Erdos478ExactSpanDeterminants

/-! # Weighted valuation cost for rational windows of every span at once -/
namespace Erdos478.AnchorQuotients
open Finset Real
open scoped Classical
noncomputable section
variable {ℓ v : ℕ}

def pairWeight (p : ℕ) (z : Label ℓ v × Label ℓ v) : ℝ :=
  ((Label.det z.1 z.2).natAbs.factorization p:ℝ)/(radius z:ℝ)^2

def weightedScore (ℓ v p Q H : ℕ) : ℝ := ∑ z∈pairs ℓ v Q H,pairWeight p z

theorem pairWeight_nonneg (p : ℕ) (z : Label ℓ v × Label ℓ v) : 0≤pairWeight p z := by
  unfold pairWeight
  positivity

theorem weightedScore_mono {p Q H R K : ℕ} (q : Q≤R) (h : H≤K) :
    weightedScore ℓ v p Q H≤weightedScore ℓ v p R K :=
  sum_le_sum_of_subset_of_nonneg (pairs_mono q h) (fun z _ _ => pairWeight_nonneg p z)

private theorem shell_cost {Q H r : ℕ} (q : 0<Q) (h : 0<H) (hr : 0<r) :
    ((shell ℓ v Q H r).card:ℝ)*(2/r:ℝ)≤24*(Q:ℝ)^4*H^2 := by
  have count := shell_card (ℓ:=ℓ) (v:=v) (Q:=Q) (H:=H) hr
  have bound : ((shell ℓ v Q H r).card:ℝ)≤2*(2*((Q:ℝ)^2*H))*(1+2*((Q:ℝ)^2*H)*r) := by exact_mod_cast count
  have q1 : (1:ℝ)≤Q := by exact_mod_cast q
  have h1 : (1:ℝ)≤H := by exact_mod_cast h
  have r1 : (1:ℝ)≤r := by exact_mod_cast hr
  have big : 1≤(Q:ℝ)^2*H*r := by
    apply one_le_mul_of_one_le_of_one_le _ r1
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ q1) h1
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<r)]
  nlinarith [mul_nonneg (show 0≤(Q:ℝ)^2*H by positivity) (sub_nonneg.mpr big)]

/-- The two inverse powers of the actual span save two powers of H simultaneously
for every subwindow. The determinant mass includes prime divisibility with multiplicity. -/
theorem weighted_budget (P : Finset ℕ) {Q H : ℕ} (q : 0<Q) (h : 0<H) :
    ∑ p∈P,weightedScore ℓ v p Q H*log p≤24*(Q:ℝ)^4*H^3*log (2*(Q:ℝ)*H) := by
  let L := log (2*(Q:ℝ)*H)
  have Lpos : 0≤L := by
    apply log_nonneg
    have q1 : (1:ℝ)≤Q := by exact_mod_cast q
    have h1 : (1:ℝ)≤H := by exact_mod_cast h
    nlinarith [one_le_mul_of_one_le_of_one_le q1 h1]
  let mass (z : Label ℓ v × Label ℓ v) := ∑ p∈P,pairWeight p z*log p
  have per (z) (m : z∈pairs ℓ v Q H) : mass z≤2/(radius z:ℝ)*L := by
    have pos : (0:ℝ)<radius z := by exact_mod_cast (radius_bounds m).1
    have total := (PrimeSpacing.valuation_log_le P _).trans (span_log_det q h m)
    have eq (p : ℕ) : pairWeight p z*log p=(((Label.det z.1 z.2).natAbs.factorization p:ℝ)*log p)/(radius z:ℝ)^2 := by
      unfold pairWeight
      ring
    unfold mass
    simp_rw [eq]
    rw [←sum_div,div_le_iff₀ (sq_pos_of_pos pos)]
    exact total.trans_eq (by dsimp [L];field_simp)
  have shellBound (r : ℕ) (hr : r∈Icc 1 H) :
      ∑ z∈shell ℓ v Q H r,mass z≤24*(Q:ℝ)^4*H^2*L := by
    calc _≤∑ _z∈shell ℓ v Q H r,2/(r:ℝ)*L := by
           apply sum_le_sum
           intro z mz
           obtain ⟨mz,eq⟩ := mem_filter.mp mz
           simpa only [eq] using per z mz
         _≤_ := by
           rw [sum_const,nsmul_eq_mul,←mul_assoc]
           exact mul_le_mul_of_nonneg_right (shell_cost q h (mem_Icc.mp hr).1) Lpos
  simp only [weightedScore,sum_mul]
  rw [sum_comm]
  change ∑ z∈pairs ℓ v Q H,mass z≤_
  have maps (z) (m : z∈pairs ℓ v Q H) : radius z∈Icc 1 H := mem_Icc.mpr (radius_bounds m)
  rw [←sum_fiberwise_of_maps_to maps]
  apply (sum_le_sum shellBound).trans_eq
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  dsimp [L]
  ring

#print axioms weightedScore_mono
#print axioms weighted_budget
end
end Erdos478.AnchorQuotients
