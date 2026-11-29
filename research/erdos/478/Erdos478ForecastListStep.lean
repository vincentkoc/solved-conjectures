import Erdos478ForecastSurvivors
import Erdos478ForecastListSplits

/-! # Loss of surviving factorial-gap forecasts at one prime length -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]
variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]

def population (P : ι → Forecast) (s : Finset ℕ) (g : Aut K) : ℕ :=
  (surviving P s (counts K g)).card

def successMass (P : ι → Forecast) (s : Finset ℕ) : ℝ :=
  uniform (Aut K) (fun g => live (population K P s g))

def excessMass (P : ι → Forecast) (s : Finset ℕ) : ℝ :=
  uniform (Aut K) (fun g => excess (population K P s g))

theorem list_step (P : ι → Forecast) (s : Finset ℕ) {l : ℕ} (hl : l.Prime)
    (hb : broad l) (h₃ : 3<l) (small : ∀ k∈s, 2≤k ∧ k<l)
    (split : ∀ i, 2 ≤ i → i ≤ l → ((rationalGap i).map (algebraMap ℚ K)).Splits) :
    successMass K P (insert l s) ≤ (1-(l:ℝ)⁻¹)*successMass K P s+
      (l:ℝ)⁻¹*(excessMass K P s-excessMass K P (insert l s)) := by
  let a (g : Aut K) := votes P s (counts K g) l true
  let b (g : Aut K) := votes P s (counts K g) l false
  let answer (g : Aut K) := decide (0<fixedGap K l g)
  let pick (g : Aut K) := decide (a g=0)
  let D (g : Aut K) := divided (a g) (b g)
  let A (g : Aut K) := live (population K P s g)
  let W := A-D
  let loss (g : Aut K) := if answer g=pick g then W g else 0
  have total (g) : population K P s g=a g+b g := (votes_partition P s (counts K g) l).symm
  have next (g) : population K P (insert l s) g=if answer g then a g else b g := by
    rw [population,surviving_step P s _ (fun h => (small l h).2.false)]
    change votes P s (counts K g) l (answer g)=_
    cases answer g <;> rfl
  have eqW (g) : W g=live (a g+b g)-divided (a g) (b g) := by
    change live (population K P s g)-_=_
    rw [total]
  have lb := weighted_choice K (Icc 2 (l-1)) hl hb h₃
    (fun k hk => by obtain ⟨u,v⟩ := mem_Icc.mp hk; omega)
    (fun k hk => by
      rcases mem_insert.mp hk with rfl|h
      · exact split _ hl.two_le le_rfl
      · obtain ⟨u,v⟩ := mem_Icc.mp h
        exact split _ u (by omega))
    W (fun g => by rw [eqW]; exact sub_nonneg.mpr (divided_le_live ..))
    (fun n g => by simp only [eqW,a,b,votes_stable K P s small n g])
    pick (fun n g => by simp only [pick,a,votes_stable K P s small n g])
  change uniform (Aut K) W≤(l:ℝ)*uniform (Aut K) loss at lb
  have pos : 0<(l:ℝ) := by exact_mod_cast hl.pos
  have gain : (l:ℝ)⁻¹*uniform (Aut K) W≤uniform (Aut K) loss := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ pos).mpr (by simpa only [mul_comm] using lb)
  have step : (fun g => live (population K P (insert l s) g))=A-loss := by
    funext g
    simp only [next,Pi.sub_apply,loss,A,total,eqW,pick]
    exact live_choice _ _ _
  have budget : uniform (Aut K) D≤excessMass K P s-excessMass K P (insert l s) := by
    rw [excessMass,excessMass,← map_sub]
    apply uniform_mono
    intro g
    simp only [Pi.sub_apply,total,next]
    exact divided_le_loss _ _ _
  change uniform (Aut K) _≤(1-(l:ℝ)⁻¹)*uniform (Aut K) A+_
  rw [step,map_sub]
  change (l:ℝ)⁻¹*uniform (Aut K) (A-D)≤_ at gain
  rw [map_sub] at gain
  linarith only [gain,mul_le_mul_of_nonneg_left budget (inv_nonneg.mpr pos.le)]

#print axioms list_step
end
end Erdos478.CollisionPatterns
