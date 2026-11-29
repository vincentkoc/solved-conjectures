import ThetaRamifiedPolynomialMean
import ThetaRamifiedEulerFactors

/-! Independent unramified prime phases at any large odd conductor. -/
namespace Arxiv.«2501.03234».ThetaUnramifiedTensorMean
open Finset Filter Real DirichletCharacter ThetaConductorFactorProduct ThetaRamifiedCharacterMean
open ThetaShiftedEulerSeries ThetaFinitePhaseApproximation ThetaPrimeTensorEnergy
open ThetaRamifiedPolynomialMean ThetaPrimitiveMomentLower
noncomputable section

def sampled {q : ℕ} (s : Finset OddPrime) (B : ℕ) (χ : Char q) := ∏ j∈s,trunc j.val (χ (j.val:ZMod q)) B
def phase {q : ℕ} (s : Finset OddPrime) (χ : Char q) := ∏ j∈s,localValue j.val (χ (j.val:ZMod q))

theorem root_close {a b ε : ℝ} (ha : 0≤a) (hb : 0≤b) (he : 0≤ε)
    (h : |a^2-b^2|≤ε^2) : |a-b|≤ε := by
  obtain ⟨L,U⟩ := abs_le.mp h
  apply abs_le.mpr;constructor
  · by_contra! h
    have E := mul_self_lt_mul_self (add_nonneg ha he) (by linarith only [h] : a+ε<b)
    nlinarith only [E,L,mul_nonneg ha he]
  · by_contra! h
    have E := mul_self_lt_mul_self (add_nonneg hb he) (by linarith only [h] : b+ε<a)
    nlinarith only [E,U,mul_nonneg hb he]

theorem tensor (s : Finset OddPrime) (B : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q → (∀ j∈s,¬j.val∣q) →
      |avg (q:=q) (sampled s B)-sqrt (polyEnergy s B)|≤ε := by
  classical
  let v := fun i : s => i.val.val
  let c := fun i (a : Fin B) => coeff (v i) a.val
  let w := fun x : s → Fin B => ∏ i,c i (x i)
  have hv (i : s) : (v i).Prime := i.val.property.1
  have hinj : Function.Injective v := fun i j h => Subtype.ext (Subtype.ext h)
  have hpos (x : s → Fin B) : 0<label v x := prod_pos (fun i _ => pow_pos (hv i).pos _)
  have H := ThetaRamifiedPolynomialMean.original (label v) w (unique_labels v hv hinj) hpos (sq_pos_of_pos he)
  filter_upwards [H] with q h
  intro inst ho hf
  have hcop (x : s → Fin B) : (label v x).Coprime q := by
    apply Nat.Coprime.prod_left
    intro i _
    exact ((hv i).coprime_iff_not_dvd.mpr (hf i.val i.property)).pow_left _
  have en : ideal q (label v) w=polyEnergy s B := by
    unfold ideal
    rw [polyEnergy,Finset.prod_subtype s (fun _ => Iff.rfl)]
    have each (i : s) : (∑ n∈range B,coeff (i.val.val:ℝ) n^2)=∑ a : Fin B,c i a^2 :=
      (Fin.sum_univ_eq_sum_range (fun n => coeff (v i) n^2) B).symm
    simp_rw [each]
    rw [Fintype.prod_sum]
    apply sum_congr rfl;intro x _
    rw [if_pos (hcop x)]
    exact (Finset.prod_pow univ 2 (fun i => c i (x i))).symm
  have eq : eval (q:=q) (label v) w=sampled s B := by
    funext χ
    rw [sampled,Finset.prod_subtype s (fun _ => Iff.rfl)]
    have g (i : s) : trunc i.val.val (χ (i.val.val:ZMod q)) B =
        ∑ a : Fin B,(c i a:ℂ)*χ (v i:ZMod q)^a.val :=
      (Fin.sum_univ_eq_sum_range (fun n => term ((v i):ℝ) (χ (v i:ZMod q)) n) B).symm
    simp_rw [g]
    rw [Fintype.prod_sum,eval]
    apply sum_congr rfl;intro x _
    simp [label,w,c,Nat.cast_prod,Finset.prod_mul_distrib]
  have E := @h inst ho
  rw [eq,en] at E
  apply root_close (avg_nonneg _) (sqrt_nonneg _) he.le
  rw [sq_sqrt (show 0≤polyEnergy s B from prod_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))]
  exact E

#print axioms root_close
#print axioms tensor
end
end Arxiv.«2501.03234».ThetaUnramifiedTensorMean
