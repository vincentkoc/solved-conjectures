import ThetaPrimeGapObstruction
import ThetaAdditiveGapCounts

/-! A quantitative negative centered-product bias for a nonzero pair of
opposite gap residues at every prime modulus q = 3 mod 4. -/
namespace Arxiv.«2501.03234».ThetaPrimeGapSigns
open Filter Finset Real MeasureTheory ThetaAdditiveGapTable ThetaAdditiveGapKernel ThetaAdditiveGapCounts
open ThetaPrimeGapObstruction ThetaCharacterPrimeMeans ThetaNaturalPrimeMeans ThetaPrimeLaw ThetaProfiniteUnits
open ThetaGapBiasThree ThetaPairBiasThree ThetaLegendreFactors ThetaAlmostPeriodicWindows ThetaAlmostPrimeDistribution
open scoped Topology
noncomputable section

def mean {q : ℕ} [NeZero q] (d : ZMod q) (X H : ℕ) : ℝ :=
  total (ThetaAdditiveGapLimit.gap d X H) test/(ThetaAdditiveGapLimit.gap d X H).card

theorem normalized {q : ℕ} [NeZero q] {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (h : Equidistributed θ)
    (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {H : ℕ → ℕ} (hH : ∀ᶠ X : ℕ in atTop,Admits θ X (H X)) (d : ZMod q) (hm : 0<kernel density d) :
    Tendsto (fun X => mean d X (H X)) atTop (𝓝 (kernel (table hAP F) d/kernel density d)) := by
  have hc := ThetaAdditiveGapCounts.mass hθ ht h hAP hF hH d
  apply ((ThetaAdditiveGapLimit.original hθ ht h hAP hF hH d).div hc hm.ne').congr'
  filter_upwards [hc.eventually_const_lt hm] with X hx
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hx.ne')

def Signed (θ : ℝ) (q : ℕ) [Fact q.Prime] : Prop := ∃ C A B : ℝ,∃ d : ZMod q,
  C≠0 ∧ d≠0 ∧ Tendsto (primeMean (fun p => (symbol q p:ℝ)*residual p)) atTop (𝓝 C) ∧
  C^2≤A ∧ B≤ -(C^2)/((q:ℝ)-2) ∧
  ∀ H : ℕ → ℕ,(∀ᶠ X : ℕ in atTop,Admits θ X (H X)) →
    Tendsto (fun X => mean (0:ZMod q) X (H X)) atTop (𝓝 A) ∧
    Tendsto (fun X => mean d X (H X)) atTop (𝓝 B) ∧ Tendsto (fun X => mean (-d) X (H X)) atTop (𝓝 B)

def Statement (θ : ℝ) : Prop := ∀ q : ℕ,[Fact q.Prime] → q%4=3 → Signed θ q

theorem original (h : DistributionInput) (hAP : ProgressionMangoldt) {θ : ℝ} (hθ : 1/6<θ) (ht : θ≤1) :
    Statement θ := by
  let β := (1/6+θ)/2
  have h₀ : 0<θ := by linarith
  have hh := ThetaAlmostPrimeCounts.limit h₀ (show β<θ by dsimp [β];linarith)
    (h β (by dsimp [β];linarith) (by dsimp [β];linarith))
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  intro q inst hq
  obtain ⟨C,hC,hspec,hl,d,hd,hu,hsym⟩ := signs q hAP hq hF
  let u := table hAP F (q:=q)
  let D (e : ZMod q) := kernel density e
  have hq' : (2:ℝ)<q := by exact_mod_cast (show 2<q by omega)
  have h₁ : 0<(q:ℝ)-1 := by linarith
  have h₂ : 0<(q:ℝ)-2 := by linarith
  have pos (e : ZMod q) : 0<D e := by
    dsimp only [D];rw [prime_kernel];split_ifs <;> positivity
  have d₀ : D 0=1/((q:ℝ)-1) := by dsimp [D];rw [prime_kernel,if_pos rfl];field_simp
  have d₁ : D d=((q:ℝ)-2)/((q:ℝ)-1)^2 := by dsimp [D];rw [prime_kernel,if_neg hd]
  have de : D (-d)=D d := by dsimp [D];rw [prime_kernel,prime_kernel,if_neg (neg_ne_zero.mpr hd),if_neg hd]
  refine ⟨C,kernel u 0/D 0,kernel u d/D d,d,hC,hd,hspec,?_,?_,?_⟩
  · rw [d₀,div_div_eq_mul_div,div_one];exact (div_le_iff₀ h₁).mp hl
  · rw [d₁,div_div_eq_mul_div,div_le_div_iff_of_pos_right h₂]
    exact (le_div_iff₀ (sq_pos_of_pos h₁)).mp hu
  · intro H hH
    refine ⟨normalized h₀ ht hh hAP hF hH _ (pos 0),normalized h₀ ht hh hAP hF hH _ (pos d),?_⟩
    have L := normalized h₀ ht hh hAP hF hH (-d) (pos (-d))
    change Tendsto _ _ (𝓝 (kernel u (-d)/D (-d))) at L
    rwa [de,show kernel u (-d)=kernel u d from hsym] at L

theorem unbounded (h : DistributionInput) (hAP : ProgressionMangoldt) {θ : ℝ} (hθ : 1/6<θ) (ht : θ≤1)
    (Q : ℕ) : ∃ q>Q,∃ hq : q.Prime,q%4=3 ∧ @Signed θ q ⟨hq⟩ := by
  obtain ⟨q,hq,hpr,hcong⟩ := Nat.forall_exists_prime_gt_and_modEq Q (q:=4) (a:=3) (by decide) (by decide)
  letI : Fact q.Prime := ⟨hpr⟩
  exact ⟨q,hq,hpr,hcong,original h hAP hθ ht q hcong⟩

#print axioms unbounded
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeGapSigns
