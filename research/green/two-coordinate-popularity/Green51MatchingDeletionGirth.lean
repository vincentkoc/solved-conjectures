import Green51OrientedMatchingDeletion
import Green51StarDeficitDensity

/-! # Odd girth after deleting endpoints in each proposed short relation -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green53ParityThreshold Green51Hyperplane Module
open scoped Classical Pointwise
namespace Green51TwoPopular

theorem density_formula {n : ℕ} (A : Finset (Cube n)) : (A.dens:ℝ)=A.card/(2:ℝ)^n := by
  simp [nnratCast_dens,Green50Downsets.Cube]

theorem deleted_girth {n s : ℕ} {η : ℝ} (np : 0≤η) (A D : Finset (Cube n))
    (nz : 0∉D) (small : ∀ z∈D,((representatives A z).card:ℝ)/(2:ℝ)^n≤η)
    (gap : threshold (2*s)+((2*s+2:ℕ):ℝ)*η/2<(A.dens:ℝ)) :
    ∀ R⊆D,Odd R.card → (∑ z∈R,z)=0 → 2*(s+1)+1 ≤ R.card := by
  intro R sub odd zero
  by_contra! h
  have cnt : R.card≤2*s+2 := by omega
  obtain ⟨A', _,bound,avoid⟩ := erase_ends A R (fun mem => nz (sub mem))
  have p : (0:ℝ)<2^n := by positivity
  have sum : (∑ z∈R, ((representatives A z).card:ℝ)) ≤ (R.card:ℝ)*(η*2^n) := by
    calc _ ≤ ∑ _z∈R, (η*2^n) := sum_le_sum (fun z hz => (div_le_iff₀ p).mp (small _ (sub hz)))
         _ = _ := by simp
  have budget : (2:ℝ)*A.card ≤ 2*A'.card + ∑ z∈R, ((representatives A z).card:ℝ) := by exact_mod_cast bound
  have sz := mul_le_mul_of_nonneg_right (show (R.card:ℝ)≤((2*s+2:ℕ):ℝ) by exact_mod_cast cnt) (mul_nonneg np p.le)
  have scaled : ((threshold (2*s)+((2*s+2:ℕ):ℝ)*η/2)*2^n)<A.card := by
    rw [density_formula] at gap
    exact (lt_div_iff₀ p).mp gap
  have den : threshold (2*s)<(A'.dens:ℝ) := by
    rw [density_formula,lt_div_iff₀ p]
    linarith only [budget,sum,sz,scaled]
  exact (not_lt.mpr (Green51GirthFrame.girth_of_density A' s den R (fun z hz => mem_compl.mpr (avoid z hz)) odd zero)) h

theorem deletion_kernel {n s : ℕ} {η : ℝ} (np : 0≤η)
    (rank : 542*n+1301 < 818*(2*(s+1)+1)) (A : Finset (Cube n))
    (diag : η<(A.dens:ℝ)) (gap : threshold (2*s)+((2*s+2:ℕ):ℝ)*η/2<(A.dens:ℝ)) :
    ∃ H : Submodule F (Cube n), n ≤ finrank F H+2 ∧
      ∀ z∈H,η < ((representatives A z).card:ℝ)/(2:ℝ)^n := by
  let D := univ.filter (fun z : Cube n => ((representatives A z).card:ℝ)/(2:ℝ)^n≤η)
  have rare (z : Cube n) (hz : z∈D) := (mem_filter.mp hz).2
  have zero : representatives A 0=A := by ext; simp [representatives]
  have nz : 0∉D := by
    intro h
    have small := rare 0 h
    rw [zero,←density_formula] at small
    exact diag.not_ge small
  obtain ⟨f,avoid⟩ := Green51MatchingDeficits.rank_four D (2*(s+1)+1) (by omega)
    (by simpa only [finrank_fin_fun] using rank) (deleted_girth np A D nz rare gap)
  have dim := f.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le f.range
  rw [finrank_fin_fun] at dim
  rw [finrank_prod,finrank_self] at cap
  refine ⟨f.ker,by omega,fun z hz => ?_⟩
  by_contra! small
  exact avoid z (mem_filter.mpr ⟨mem_univ _,small⟩) (LinearMap.mem_ker.mp hz)

end Green51TwoPopular

#print axioms Green51TwoPopular.density_formula
#print axioms Green51TwoPopular.deleted_girth
#print axioms Green51TwoPopular.deletion_kernel
