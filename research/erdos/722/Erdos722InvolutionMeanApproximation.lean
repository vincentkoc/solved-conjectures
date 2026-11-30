import Erdos722InvolutionPointDegrees
import Erdos722SparseLabelProbability
import Erdos722CriticalRegularPackingLimits

/-! The mean number of involution-fixed blocks depends on the coverage of the partial design and the involution density. -/
namespace Erdos722.RegularPoisson
open Finset Filter Topology SparseTarget HigherRegularPacking RegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def coverage (D : Finset (Finset G)) (r k : ℕ) : ℝ :=
  (D.card:ℝ)*k.choose r/(Fintype.card G).choose r

def involutionDensity (G : Type*) [Group G] [Fintype G] : ℝ :=
  ((involutions G).card:ℝ)/Fintype.card G

def flagMean (D : Finset (Finset G)) (m : ℕ) : ℝ :=
  (D.card:ℝ)*(involutions G).card*(Fintype.card G/2).choose m/(Fintype.card G).choose (2*m)

def exceptionalRate (v a k : ℕ) : ℝ := (v:ℝ)^a/v.choose k

theorem exceptionalRate_vanish {a k : ℕ} (gap : a<k) :
    Tendsto (fun v => exceptionalRate v a k) atTop (𝓝 0) := by
  have powlim : HasPowerLimit (fun v : ℕ => (v:ℝ)^a) (a:ℤ) 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with v hv
    simp [zpow_natCast,show (v:ℝ)≠0 by exact_mod_cast hv.ne']
  have h := powlim.div (HasPowerLimit.choose 0 k) (by positivity)
  simpa only [exceptionalRate,Nat.sub_zero] using h.vanish (by omega)

theorem involution_flag_gap {r m : ℕ} (D : Finset (Finset G)) (dc : D.card≤(Fintype.card G)^r) :
    |flagMean D m-blockMean (2*m) D (involutionBlocks G (2*m))| ≤
      exceptionalRate (Fintype.card G) (r+2+(2*m)/4) (2*m) := by
  let v := Fintype.card G
  let I := (involutions G).card
  let F := (v/2).choose m
  let T := (involutionBlocks G (2*m)).card
  let K : ℝ := v.choose (2*m)
  have bounds := involution_union_counts (G:=G) m
  have small : T≤I*F := bounds.1
  have big : I*F≤T+I^2*v^((2*m)/4) := bounds.2
  have isz : I≤v := (involutions G).card_le_univ
  have err : D.card*(I^2*v^((2*m)/4))≤v^(r+2+(2*m)/4) := by
    rw [pow_add,pow_add,mul_assoc]
    exact Nat.mul_le_mul dc (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left isz 2))
  have gap : D.card*(I*F)≤D.card*T+v^(r+2+(2*m)/4) := by
    have h := Nat.mul_le_mul_left D.card big
    rw [mul_add] at h
    exact h.trans (Nat.add_le_add_left err _)
  have ord : (D.card:ℝ)*T≤D.card*(I*F:ℕ) := by exact_mod_cast Nat.mul_le_mul_left D.card small
  have er : (D.card:ℝ)*(I*F:ℕ)≤D.card*T+(v:ℝ)^(r+2+(2*m)/4) := by exact_mod_cast gap
  change |(D.card:ℝ)*I*F/K-D.card*T/K| ≤ (v:ℝ)^_/K
  rw [mul_assoc,←Nat.cast_mul,←sub_div,abs_div,abs_of_nonneg (sub_nonneg.mpr ord),
    abs_of_nonneg (show 0≤K from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (by linarith only [er]) (Nat.cast_nonneg _)

omit [Group G] in
theorem coverage_le_one {r k : ℕ} {D : Finset (Finset G)} (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (fits : r≤Fintype.card G) :
    coverage D r k≤1 := by
  apply (div_le_one (by exact_mod_cast Nat.choose_pos fits)).mpr
  exact_mod_cast partial_block_count D uniform thin

theorem involutionDensity_le_one : involutionDensity G≤1 := by
  apply (div_le_one (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G))).mpr
  exact_mod_cast (involutions G).card_le_univ

theorem flagMean_factor (D : Finset (Finset G)) (r : ℕ) (fits : 2*r+2≤Fintype.card G) :
    flagMean D (r+1) = coverage D r (2*r+2)*involutionDensity G*
      ((Fintype.card G:ℝ)*selfEnvelope (Fintype.card G) r (2*r+2)) := by
  let v := Fintype.card G
  have vn : (v:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G).ne'
  have kr : ((2*r+2).choose r:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (by omega : r≤2*r+2)).ne'
  have vr : (v.choose r:ℝ)≠0 := by
    exact_mod_cast (Nat.choose_pos ((by omega : r≤2*r+2).trans fits)).ne'
  have vk : (v.choose (2*r+2):ℝ)≠0 := by exact_mod_cast (Nat.choose_pos fits).ne'
  dsimp [flagMean,coverage,involutionDensity,selfEnvelope,selfNumerator]
  rw [if_pos (show 2∣2*r+2 from ⟨r+1,by ring⟩),show (2*r+2)/2=r+1 by omega,show 2*(r+1)=2*r+2 by ring]
  change (D.card:ℝ)*(involutions G).card*(v/2).choose (r+1)/v.choose (2*r+2)=_
  dsimp only [v] at vn vr vk ⊢
  field_simp

def meanEnvelope (v r : ℕ) : ℝ :=
  exceptionalRate v (r+2+(2*r+2)/4) (2*r+2) + |(v:ℝ)*selfEnvelope v r (2*r+2)-evenBoundary r|

theorem meanEnvelope_vanish {r : ℕ} (rank : 2≤r) :
    Tendsto (fun v => meanEnvelope v r) atTop (𝓝 0) := by
  have rem := exceptionalRate_vanish (by omega : r+2+(2*r+2)/4<2*r+2)
  have err := ((even_boundary_limit r).sub (tendsto_const_nhds (x:=evenBoundary r))).abs
  simpa [meanEnvelope] using rem.add err

theorem mean_approximation (D : Finset (Finset G)) {r : ℕ}
    (uniform : ∀ A∈D,A.card=2*r+2) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (fits : 2*r+2≤Fintype.card G) :
    |blockMean (2*r+2) D (involutionBlocks G (2*r+2))-coverage D r (2*r+2)*involutionDensity G*evenBoundary r|
      ≤ meanEnvelope (Fintype.card G) r := by
  let v := Fintype.card G
  let k := 2*r+2
  let f := flagMean D (r+1)
  let μ := blockMean k D (involutionBlocks G k)
  let w := coverage D r k*involutionDensity G
  have kr : r≤k := by dsimp [k];omega
  have dc : D.card≤v^r := (Nat.le_mul_of_pos_right _ (Nat.choose_pos kr)).trans
    ((partial_block_count D uniform thin).trans (Nat.choose_le_pow ..))
  have gap : |μ-f|≤exceptionalRate v (r+2+k/4) k := by
    rw [abs_sub_comm]
    simpa only [f,μ,k,show 2*(r+1)=2*r+2 by ring] using involution_flag_gap (m:=r+1) D dc
  have factor : f=w*((v:ℝ)*selfEnvelope v r k) := flagMean_factor D r fits
  have nn : 0≤w := by dsimp [w,coverage,involutionDensity];positivity
  have low : w≤1 := mul_le_one₀ (coverage_le_one uniform thin (kr.trans fits))
    (by dsimp [involutionDensity];positivity) involutionDensity_le_one
  change |μ-w*evenBoundary r|≤_
  calc
    _ ≤ |μ-f|+|f-w*evenBoundary r| := abs_sub_le ..
    _ ≤ exceptionalRate v (r+2+k/4) k+|(v:ℝ)*selfEnvelope v r k-evenBoundary r| := by
      apply add_le_add gap
      rw [factor,←mul_sub,abs_mul,abs_of_nonneg nn]
      exact mul_le_of_le_one_left (abs_nonneg _) low
    _ = _ := rfl

#print axioms flagMean_factor
#print axioms meanEnvelope_vanish
#print axioms mean_approximation

#print axioms exceptionalRate_vanish
#print axioms involution_flag_gap
#print axioms coverage_le_one
#print axioms involutionDensity_le_one
end
end Erdos722.RegularPoisson
