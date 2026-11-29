import ThetaProductEnclosure

/-! Integer roundoff certificates for finite truncations of the prime-conductor constant. -/
namespace Arxiv.«2501.03234».ThetaConductorProductCertificate
open Finset Real ThetaConductorFactorProduct ThetaFinitePhaseApproximation ThetaLocalConductorFactor
open ThetaProductEnclosure
noncomputable section

def numerator (t : ℕ) : ℕ := (t^6+3*t^4+t^2)*(t-1)^2+t^2*(t^2-1)
def denominator (t : ℕ) : ℕ := (t-1)^2*(t^2-1)^3

def included (t : ℕ) : Prop := t.Prime ∧ 3≤t
theorem factorial_test {n B : ℕ} (hn : 3≤n) (lo : B<n) (hi : n<(B+1)^2) :
    n.Coprime B.factorial ↔ included n := by
  rw [Nat.coprime_factorial_iff (by omega : n≠1)]
  constructor
  · intro h
    refine ⟨?_,hn⟩
    by_contra hnp
    have H := Nat.minFac_sq_le_self (show 0<n by omega) hnp
    have E := Nat.pow_le_pow_left (show B+1≤n.minFac by omega) 2
    omega
  · rintro ⟨hp,_⟩
    simpa [hp.minFac_eq] using lo

instance (t : ℕ) : Decidable (included t) :=
  if h : 90<t ∧ t<91^2 then
    decidable_of_iff (t.Coprime (Nat.factorial 90))
      (factorial_test (by omega) h.1 (by simpa using h.2))
  else inferInstanceAs (Decidable (t.Prime ∧ 3≤t))

def interval (scale : ℕ) : ℕ → ℕ×ℕ
  | 0 => (scale,scale)
  | t+1 =>
    let e := interval scale t
    if included t then
      (e.1*numerator t/denominator t,e.2*numerator t/denominator t+1)
    else e

def cutoff (N : ℕ) : Finset OddPrime := (range N).subtype (fun t => t.Prime ∧ 3≤t)
def finiteFactor (t : ℕ) : ℝ := if included t then factor t else 1

theorem ratio {t : ℕ} (ht : included t) : 0<denominator t ∧
    factor t=(numerator t:ℝ)/denominator t := by
  have A : 1≤t := by have := ht.2;omega
  have B : 1≤t^2 := Nat.one_le_pow _ _ A
  have ht' : (1:ℝ)<t := by exact_mod_cast ht.1.one_lt
  have htz : (0:ℝ)<t := by linarith
  have ht₂ : 0<(t:ℝ)^2-1 := by nlinarith
  constructor
  · unfold denominator;have : 0<t-1 := by have := ht.2;omega
    have : 0<t^2-1 := by have := ht.2;nlinarith [Nat.sub_add_cancel B]
    positivity
  · rw [factor,numerator,denominator]
    push_cast [Nat.cast_sub A,Nat.cast_sub B]
    rw [show 1-1/(t:ℝ)^2=((t:ℝ)^2-1)/t^2 by field_simp]
    field_simp [htz.ne',(sub_pos.mpr ht').ne',ht₂.ne']

theorem value (N : ℕ) : blockEnergy (cutoff N)=∏ j∈range N,finiteFactor j := by
  rw [blockEnergy,cutoff,prod_subtype_eq_prod_filter (s:=range N) (fun j : ℕ => factor (j:ℝ)),prod_filter]
  apply prod_congr rfl; intro j _
  by_cases h : included j
  · simp [finiteFactor,h,show j.Prime ∧ 3≤j from h]
  · simp [finiteFactor,h,show ¬(j.Prime ∧ 3≤j) from h]

theorem encloses (scale N : ℕ) : ((interval scale N).1:ℝ) ≤ scale*blockEnergy (cutoff N) ∧
    scale*blockEnergy (cutoff N) ≤ ((interval scale N).2:ℝ) := by
  simp only [value]
  induction N with
  | zero => simp [interval]
  | succ N ih =>
    rw [prod_range_succ,interval,finiteFactor]
    by_cases h : included N
    · rw [if_pos h,if_pos h]
      obtain ⟨hd,hr⟩ := ratio h
      let a := (interval scale N).1
      let b := (interval scale N).2
      have hl := Nat.div_mul_le_self (a*numerator N) (denominator N)
      have hu : b*numerator N ≤ (b*numerator N/denominator N+1)*denominator N := by
        have e := Nat.mod_add_div (b*numerator N) (denominator N)
        have u := Nat.mod_lt (b*numerator N) hd
        nlinarith only [e,u]
      have H : 0<(denominator N:ℝ) := Nat.cast_pos.mpr hd
      let P := (scale:ℝ)*∏ j∈range N,finiteFactor j
      have hl' : (a*numerator N/denominator N:ℕ) ≤ (a:ℝ)*numerator N/denominator N := by
        apply (le_div_iff₀ H).mpr;exact_mod_cast hl
      have hu' : (b:ℝ)*numerator N/denominator N ≤ ((b*numerator N/denominator N+1:ℕ):ℝ) := by
        apply (div_le_iff₀ H).mpr;exact_mod_cast hu
      have hf : 0≤(numerator N:ℝ)/denominator N := by positivity
      rw [hr,←mul_assoc]
      constructor
      · exact hl'.trans (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right ih.1 hf)
      · exact (mul_le_mul_of_nonneg_right ih.2 hf).trans (by simpa only [mul_div_assoc] using hu')
    · simpa [h] using ih

#print axioms value
#print axioms encloses
end
end Arxiv.«2501.03234».ThetaConductorProductCertificate
