import Erdos478ForecastProduct
import Erdos478IntegerGapObservables

/-! # Limiting prime frequencies of errors in predicting factorial collisions -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial Filter Topology FrobeniusCounts FirstCollision BinaryGap GapDensity SplittingDensity
open scoped Classical
noncomputable section

def extend (T : Finset ℕ) (a : T → ℕ) (k : ℕ) := if h : k∈T then a ⟨k,h⟩ else 0

theorem errors_extend {s : Finset ℕ} {J : ℕ} (P : Forecast) (x : ℕ → ℕ)
    (inside : ∀ l∈s, 2≤l ∧ l≤J) :
    errors s P (extend (Icc 2 J) (fun i => x i.val))=errors s P x := by
  apply errors_eq
  intro l hl
  obtain ⟨lo,hi⟩ := inside l hl
  exact ⟨lo,fun k hk hkl => by simp [extend,mem_Icc.mpr ⟨hk,hkl.trans hi⟩]⟩

def missLaw (J : ℕ) (s : Finset ℕ) (P : Forecast) (t : ℕ) : ℝ :=
  density (Icc 2 J) (fun a => errors s P (extend (Icc 2 J) a)≤t)

theorem model_missLaw {s : Finset ℕ} {J : ℕ} (P : Forecast) (t : ℕ) (inside : ∀ l∈s, 2≤l ∧ l≤J) :
    missLaw J s P t=uniform (Aut (FieldOf (Icc 2 J)))
      (fun g => if errors s P (counts (FieldOf (Icc 2 J)) g)≤t then 1 else 0) := by
  apply congrArg (uniform _)
  funext g
  let x := counts (FieldOf (Icc 2 J)) g
  have eq := errors_extend P x inside
  by_cases h : errors s P x≤t
  · exact (if_pos (eq.le.trans h)).trans (if_pos h).symm
  · exact (if_neg (fun le => h (eq.ge.trans le))).trans (if_neg h).symm

/-- The observations fed to the predictor are the actual positive endpoint counts.
The limit uses all rational primes through the inclusive cutoff. -/
theorem forecast_limit (pit : DegreeOnePrimeIdealTheorem) {s : Finset ℕ} {J : ℕ}
    (P : Forecast) (t : ℕ) (inside : ∀ l∈s, 2≤l ∧ l≤J) :
    Tendsto (fun X => GapSieve.fraction X (fun p => errors s P (fun k => (endpoints k p).card)≤t))
      atTop (𝓝 (missLaw J s P t)) := by
  apply density_limit pit _ (fun _ h => (mem_Icc.mp h).1) _ _ 0
  intro p _ _
  rw [errors_extend P (fun k => (endpoints k p).card) inside]

theorem forecast_tail {s : Finset ℕ} {J : ℕ} (P : Forecast) (t : ℕ)
    (good : ∀ l∈s, l.Prime ∧ broad l ∧ 3<l ∧ l≤J) {z : ℝ} (hz : 0<z) (hz' : z≤1) :
    missLaw J s P t≤(∏ l∈s, (1-(1-z)/(l:ℝ)))/z^t := by
  let K := FieldOf (Icc 2 J)
  let : Normal ℚ K := SplittingField.instNormal _
  have inside (l) (hl : l∈s) := And.intro (good l hl).1.two_le (good l hl).2.2.2
  rw [model_missLaw P t inside]
  let w (g : Aut K) : ℝ := if errors s P (counts K g)≤t then 1 else 0
  have le (g : Aut K) : ((z^t) • w) g≤z^errors s P (counts K g) := by
    simp only [Pi.smul_apply,smul_eq_mul,w]
    split_ifs with h
    · simpa only [mul_one] using pow_le_pow_of_le_one hz.le hz' h
    · simp [pow_nonneg hz.le]
  have b := uniform_mono le
  rw [map_smul,smul_eq_mul] at b
  apply (le_div_iff₀ (pow_pos hz _)).mpr
  rw [mul_comm]
  exact b.trans (forecast_product K s P (fun l hl => by obtain ⟨p,b,h,_⟩ := good l hl; exact ⟨p,b,h⟩)
    (fun l hl i hi hil => gap_splits (fun k hk => by have := (mem_Icc.mp hk).1; omega)
      (mem_Icc.mpr ⟨hi,hil.trans (inside l hl).2⟩)) hz.le hz')

#print axioms errors_extend
#print axioms model_missLaw
#print axioms forecast_limit
#print axioms forecast_tail
end
end Erdos478.CollisionPatterns
