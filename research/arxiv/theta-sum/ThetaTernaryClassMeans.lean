import ThetaPrimeTargetSummands

/-! The conditional mean of the actual theta residual at a prime summand
differs according to the residue of the prime target modulo three. -/
namespace Arxiv.«2501.03234».ThetaTernaryClassMeans
open Finset Filter ThetaPrimeTargetSummands ThetaTernaryResidualProfile ThetaCharacterThree
open ThetaCharacterPrimeMeans ThetaCharacterCoefficient ThetaNaturalPrimeMeans ThetaPrimeDensity
open ThetaCalibratedCone ThetaFivePrimeMoment ThetaDiagonalConstant
open scoped Topology
noncomputable section

private theorem split_class {f : ℕ → ℝ} {D B s : ℝ} {r : ℕ}
    (hrs : (r=1 ∧ s=1) ∨ (r=2 ∧ s= -1)) (hAP : ProgressionMangoldt)
    (hD : Tendsto (primeMean f) atTop (𝓝 D))
    (hB : Tendsto (primeMean (fun p => (chi p:ℝ)*f p)) atTop (𝓝 B)) :
    Tendsto (classMean r f) atTop (𝓝 (D+s*B)) := by
  let v (p : ℕ) := (f p+s*((chi p:ℝ)*f p))/2
  have hv : Tendsto (primeMean v) atTop (𝓝 ((D+s*B)/2)) := by
    apply ((hD.add (hB.const_mul s)).div_const 2).congr'
    filter_upwards with X
    dsimp [primeMean,v]
    rw [←sum_div,sum_add_distrib,←mul_sum]
    ring
  have hsel : Tendsto (primeMean (fun p => if p%3=r then f p else 0)) atTop (𝓝 ((D+s*B)/2)) := by
    apply primeMean_of_close (g:=v) _ hv
    intro ε hε
    filter_upwards [eventually_gt_atTop 3] with p hp hpr
    have h₀ : ¬3∣p := fun h => by rcases (Nat.dvd_prime hpr).mp h with h|h <;> omega
    have hmod : p%3=1 ∨ p%3=2 := by
      have := Nat.dvd_iff_mod_eq_zero.not.mp h₀
      omega
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ := hrs <;> obtain h|h := hmod <;>
      simpa [h,chi,v,show ∀ x : ℝ,(x+x)/2=x by intro x;ring] using hε
  have hc : r.Coprime 3 ∧ r<3 := by rcases hrs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hd := class_prime_density hAP (q:=3) (by decide) hc.1 hc.2
  rw [show Nat.totient 3=2 by decide] at hd
  have ht := hsel.div hd (by norm_num)
  norm_num only [Nat.cast_ofNat] at ht
  rw [show (D+s*B)/2/(1/(2:ℝ))=D+s*B by ring] at ht
  apply ht.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop (0:ℕ)] with X hx
  simp only [Pi.div_apply,primeMean,classMean,primeSet,sum_filter]
  have hp : (X.primeCounting:ℝ)≠0 := by exact_mod_cast hx.ne'
  field_simp
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases h : p%3=r <;> simp [h]

theorem original {e : ℕ} (he : 32≤e) (h48 : e≤48) (hk : Kernel e) {β θ b C : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : ThetaLocalPrimeCounts.Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hres : OrdinaryResidues θ) (hAP : ProgressionMangoldt) :
    let f (p : ℕ) := summand θ p (fun a => (S a:ℝ)/a-Real.log a/2)
    Tendsto (classMean 1 f) atTop (𝓝 (diagonalConstant+characterConstant/3)) ∧
    Tendsto (classMean 2 f) atTop (𝓝 (diagonalConstant-characterConstant/3)) ∧
    0<characterConstant := by
  have hm : Models θ := fun _ hη => models he h48 hk hβ hθ htop ord hb hC h₃ h₅ hres hη
  obtain ⟨hD,hB⟩ := means hm hAP
  have h₁ := split_class (Or.inl ⟨rfl,rfl⟩) hAP hD hB
  have h₂ := split_class (Or.inr ⟨rfl,rfl⟩) hAP hD hB
  obtain ⟨B,hpos,hlim,_⟩ := S_class_prime_means hAP
  have heq := tendsto_nhds_unique hlim (prime_character_exact hAP)
  refine ⟨?_,?_,?_⟩
  · change Tendsto (classMean 1 (fun p => summand θ p ThetaCharacterPrimeMeans.residual)) atTop _
    simpa only [one_mul] using h₁
  · change Tendsto (classMean 2 (fun p => summand θ p ThetaCharacterPrimeMeans.residual)) atTop _
    simpa only [neg_one_mul,sub_eq_add_neg] using h₂
  · rw [←heq]
    exact lt_of_lt_of_le (by positivity) hpos

#print axioms original
end
end Arxiv.«2501.03234».ThetaTernaryClassMeans
