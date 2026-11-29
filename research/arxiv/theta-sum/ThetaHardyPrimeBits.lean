import ThetaHardyDirichletProfile
import ThetaCoprimeHaarTests

/-! Odd prime coefficients of the Hardy Dirichlet profile encode orthogonal parity signs. -/
noncomputable section
open Finset MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyPrimeBits
open ThetaHardyDirichletProfile ThetaHardyPowerFunction ThetaHardyPowerReflection
open ThetaHardyPowerPeriods ThetaProfiniteUnits ThetaSignedExtremeSpectrum ThetaPeriodMeans

def bit (p : ℕ) := cylindrical (1,p)

theorem coefficient_prime {p : ℕ} (hp : p.Prime) (ho : p%2=1) (x : G) :
    coefficient x p=bit p x+1 := by
  classical
  let a : product ⁻¹' {p} := ⟨(1,p),by simp [product]⟩
  let b : product ⁻¹' {p} := ⟨(p,1),by simp [product]⟩
  have hab : a≠b := fun h => hp.ne_one (congrArg (fun t : product ⁻¹' {p} => t.val.1) h).symm
  have cover (z : product ⁻¹' {p}) : z=a ∨ z=b := by
    obtain ⟨⟨u,v⟩,h⟩ := z
    change u*v=p at h
    rcases hp.eq_one_or_self_of_dvd u ⟨v,h.symm⟩ with h'|h'
    · subst u
      simp only [one_mul] at h
      subst v
      exact Or.inl rfl
    · subst u
      have hv : v=1 := Nat.mul_left_cancel hp.pos (h.trans (Nat.mul_one p).symm)
      subst v
      exact Or.inr rfl
  unfold coefficient
  rw [tsum_eq_sum (s:={a,b}) (fun z hz => False.elim (hz (by simpa using cover z)))]
  rw [sum_insert (by simpa using hab),sum_singleton]
  change amplitude x (1,p)+amplitude x (p,1)=_
  have h₁ : primitive (1,p) := by simp [primitive,ho]
  have h₂ : primitive (p,1) := by simp [primitive,ho]
  simp [amplitude,h₁,h₂,bit,cylindrical,ThetaProfiniteUnits.cylinder,rowSign]

lemma continuous_bit (p : ℕ) : Continuous (bit p) := continuous_cylinder p (fun n => rowSign n (1,p))
lemma abs_bit (p : ℕ) (x : G) : |bit p x|=1 := abs_sign _ _
lemma square (p : ℕ) (x : G) : bit p x ^ 2=1 := by
  rw [← sq_abs,abs_bit,one_pow]

theorem balanced {p : ℕ} (hp : p.Prime) (ho : p%2=1) : (∫ x, bit p x ∂haar)=0 := by
  have h (x : G) : bit p (opposite*x)= -bit p x := primitive_flip (by simp [primitive,ho]) hp.ne_one x
  have hh := integral_mul_left_eq_self (μ:=haar) (bit p) opposite
  simp_rw [h] at hh
  rw [integral_neg] at hh
  linarith

lemma orthogonal_lt {q p : ℕ} (hq : 0<q) (h : q<p) (hp : p.Prime) (ho : p%2=1) :
    (∫ x, bit q x*bit p x ∂haar)=0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hc := onMod_lift (Nat.dvd_factorial hq le_rfl) (local_period (1,q))
  exact (ThetaCoprimeHaarTests.product (hp.coprime_factorial_of_lt h).symm hc (local_period (1,p))).trans
      (by change _*(∫ x,bit p x ∂haar)=0;rw [balanced hp ho,mul_zero])

#print axioms coefficient_prime
#print axioms balanced
#print axioms orthogonal_lt
end Arxiv.«2501.03234».ThetaHardyPrimeBits
