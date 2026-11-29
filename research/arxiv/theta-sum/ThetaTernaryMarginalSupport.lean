import ThetaTernaryRowMinorization
import ThetaTernaryLipschitzModels
import ThetaFullResidualSupport
import ThetaLocalIntervalTests

/-! Uniform lower mass for nonnegative summand tests and prescribed open
intervals of the original centered theta residual. -/
namespace Arxiv.«2501.03234».ThetaTernaryMarginalSupport
open Finset Filter Real ThetaTernaryDeletion ThetaTernaryWindows ThetaTernarySummandApproximation
open ThetaFivePrimeMoment ThetaCalibratedCone ThetaCharacterPrimeMeans ThetaPrimeLaw ThetaConditionalRows
open ThetaPeriodMeans ThetaTernaryResidualProfile ThetaTernaryPeriodicBias ThetaNaturalPrimeMeans
open scoped Topology
noncomputable section
local instance (k : ℕ) : NeZero k.factorial := ⟨(Nat.factorial_pos k).ne'⟩

theorem dominance {e : ℕ} (he : 32≤e) (h48 : e≤48) (hk : Kernel e) {β θ b C : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : ThetaLocalPrimeCounts.Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hres : OrdinaryResidues θ) (hAP : ProgressionMangoldt)
    (φ : ℝ → ℝ) (hn : ∀ x,0≤φ x) (hφ : ∀ x y,|φ x-φ y|≤|x-y|) {L c : ℝ}
    (hL : ∀ᶠ X : ℕ in atTop,L≤primeMean (fun p => φ (residual p)) X) (hc : c<L/2) :
    ∀ᶠ n : ℕ in atTop,Odd n → c < summand θ n (fun p => φ ((S p:ℝ)/p-log p/2)) := by
  let η := (L/2-c)/4
  have hη : 0<η := by dsimp [η];linarith
  obtain ⟨k,g,hg,hglobal,hodd⟩ := ThetaTernaryLipschitzModels.models he h48 hk hβ hθ htop ord
    hb hC h₃ h₅ hres φ hφ hη
  let v := fun p => φ (g p)
  have hv : OnMod k.factorial v := fun p => congrArg φ (hg p)
  have hm : L-η≤unitMean k.factorial v := by
    apply ge_of_tendsto (periodic_prime_mean hAP hv)
    filter_upwards [hL,hglobal] with X hl hh
    have h := (abs_le.mp hh).2
    change L-η≤primeMean (fun p => φ (g p)) X
    linarith only [h,hl]
  filter_upwards [hodd] with n he hnodd
  have hmin := ThetaTernaryRowMinorization.half (M:=k.factorial) n hnodd v (fun p => hn (g p))
  have h := (abs_le.mp (he hnodd)).1
  change c < summand θ n (fun p => φ (residual p))
  change -(2*η) ≤ summand θ n (fun p => φ (residual p))-image k.factorial v n at h
  dsimp [η] at h hm
  linarith only [h,hmin,hm,hc]

open ThetaLocalIntervalTests in
theorem positive_tent (hAP : ProgressionMangoldt) (y : ℝ) {d : ℝ} (hd : 0<d) :
    ∃ L : ℝ,0<L ∧ ∀ᶠ X : ℕ in atTop,L≤primeMean (fun p => tent y d (residual p)) X := by
  obtain ⟨δ,hδ,H⟩ := ThetaFullResidualSupport.density hAP (q:=1) (r:=0) (by decide) (by decide)
    (by decide) y (half_pos hd)
  refine ⟨δ*(d/2),mul_pos hδ (half_pos hd),?_⟩
  filter_upwards [H,Nat.tendsto_primeCounting.eventually_gt_atTop (0:ℕ)] with X hx hX
  let A := ThetaFullResidualSupport.hits 1 0 y (d/2) X
  have hp : 0<(X.primeCounting:ℝ) := by exact_mod_cast hX
  have hm (p : ℕ) (hp : p∈A) : p∈Nat.primesLE X ∧ |residual p-y|<d/2 := by
    simpa only [A,ThetaFullResidualSupport.hits,ThetaPrimeDensity.primeSet,mem_filter,Nat.mod_one,true_and] using hp
  have hs : ∑ _p∈A,d/2≤∑ p∈Nat.primesLE X,tent y d (residual p) := by
    apply (sum_le_sum (s:=A) (f:=fun _ => d/2) (g:=fun p => tent y d (residual p)) (fun p ha =>
      (show d/2≤d-|residual p-y| by linarith only [(hm p ha).2]).trans (le_max_right ..))).trans
    exact sum_le_sum_of_subset_of_nonneg (fun _ ha => (hm _ ha).1) (fun _ _ _ => le_max_left ..)
  rw [primeMean,le_div_iff₀ hp]
  simp only [sum_const,nsmul_eq_mul] at hs
  change δ*X.primeCounting≤(A.card:ℝ) at hx
  nlinarith only [hs,mul_le_mul_of_nonneg_right hx (half_pos hd).le]

open ThetaLocalIntervalTests

def hits (A : Finset ℕ) (n : ℕ) (y d : ℝ) :=
  (triples A A A n).filter (fun t : ℕ×ℕ×ℕ => |ThetaCharacterPrimeMeans.residual t.1-y|<d)

theorem tent_upper (A : Finset ℕ) (n : ℕ) (y : ℝ) {d : ℝ} (hd : 0<d) :
    first A n (fun p => tent y d (residual p))≤d*(hits A n y d).card := by
  let T := triples A A A n
  have h (t : ℕ×ℕ×ℕ) : tent y d (residual t.1) ≤ if |residual t.1-y|<d then d else 0 := by
    unfold tent
    split_ifs with hh
    · exact max_le hd.le (sub_le_self _ (abs_nonneg _))
    · exact max_le (le_refl _) (sub_nonpos.mpr (le_of_not_gt hh))
  have hh := sum_le_sum (s:=T) (fun t _ => h t)
  simpa only [T,first,hits,sum_ite,zero_mul,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_comm d] using hh

theorem interval {e : ℕ} (he : 32≤e) (h48 : e≤48) (hk : Kernel e) {β θ b C : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : ThetaLocalPrimeCounts.Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hres : OrdinaryResidues θ) (hAP : ProgressionMangoldt)
    (y : ℝ) {d : ℝ} (hd : 0<d) :
    ∃ α : ℝ, 0<α ∧ ∀ᶠ n : ℕ in atTop,Odd n →
      α*((triples (window n θ) (window n θ) (window n θ) n).card:ℝ)≤(hits (window n θ) n y d).card := by
  obtain ⟨L,hL,hmean⟩ := positive_tent hAP y hd
  have hφ (x z : ℝ) : |tent y d x-tent y d z|≤|x-z| := by
    simpa only [Real.dist_eq,sub_zero,NNReal.coe_one,one_mul] using (lip y d 0).dist_le_mul x z
  have hh := dominance he h48 hk hβ hθ htop ord hb hC h₃ h₅ hres hAP (tent y d)
    (fun x => le_max_left ..) hφ hmean (show L/4<L/2 by linarith)
  refine ⟨L/4/d,by positivity,?_⟩
  filter_upwards [hh] with n hn ho
  let A := window n θ
  let N := (triples A A A n).card
  have ho' := hn ho
  change L/4<first A n (fun p => tent y d (residual p))/(N:ℝ) at ho'
  by_cases hz : N=0
  · change (L/4/d)*(N:ℝ)≤(hits A n y d).card
    simp [hz]
  · have hpos : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hw := (lt_div_iff₀ hpos).mp ho'
    have ht := tent_upper A n y hd
    change (L/4/d)*(N:ℝ)≤(hits A n y d).card
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [hw,ht]

#print axioms tent_upper
#print axioms interval

#print axioms dominance
#print axioms positive_tent
end
end Arxiv.«2501.03234».ThetaTernaryMarginalSupport
