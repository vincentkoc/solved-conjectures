import SubprimeTwoRunReturn

/-! Monotonicity in all four reciprocal node divisors reduces each box sign test to its two run axes. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def hCoeff (t : ℚ) : ℚ := (2+t)/3
def jCoeff (t : ℚ) : ℚ := (4-t)/3
def cCoeff (t : ℚ) : ℚ := (1-t)/3

/-- Trace expansion after subtracting the determinant from its top-degree coefficient. -/
theorem expanded (t s p q u v : ℚ) : characteristic t s p q u v = 1 -
    (hCoeff t*hCoeff s*(p*u) + hCoeff t*jCoeff s*(p*u*v) +
     cCoeff t*jCoeff s*(p*v) + jCoeff t*hCoeff s*(p*q*u) +
     (jCoeff t*jCoeff s-t*s)*(p*q*u*v) + hCoeff t*jCoeff s*(p*q*v) +
     jCoeff t*cCoeff s*(q*u) + jCoeff t*hCoeff s*(q*u*v) + hCoeff t*hCoeff s*(q*v)) := by
  unfold characteristic block averageMatrix nodeMatrix LinearPair.comp hCoeff jCoeff cCoeff
  ring

theorem node_antitone {t s p q u v P Q U V : ℚ}
    (ht : -1/2 ≤ t ∧ t ≤ 1/4) (hs : -1/2 ≤ s ∧ s ≤ 1/4)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hP : p ≤ P) (hQ : q ≤ Q) (hU : u ≤ U) (hV : v ≤ V) :
    characteristic t s P Q U V ≤ characteristic t s p q u v := by
  have hh (x : ℚ) (hx : -1/2 ≤ x ∧ x ≤ 1/4) :
      0 ≤ hCoeff x ∧ 1 ≤ jCoeff x ∧ 0 ≤ cCoeff x ∧ |x| ≤ 1 := by
    simp only [hCoeff,jCoeff,cCoeff,abs_le]
    obtain ⟨h₁,h₂⟩ := hx
    and_intros <;> linarith
  obtain ⟨ht₁,ht₂,ht₃,hta⟩ := hh t ht
  obtain ⟨hs₁,hs₂,hs₃,hsa⟩ := hh s hs
  have hjt : 0 ≤ jCoeff t := by linarith
  have hjs : 0 ≤ jCoeff s := by linarith
  have hts : t*s ≤ 1 := calc
    t*s ≤ |t*s| := le_abs_self _
    _ = |t| * |s| := abs_mul _ _
    _ ≤ 1*1 := mul_le_mul hta hsa (abs_nonneg _) zero_le_one
    _ = 1 := one_mul _
  have htop : 0 ≤ jCoeff t*jCoeff s-t*s := by
    have hprod := mul_le_mul ht₂ hs₂ (by norm_num : (0:ℚ)≤1) hjt
    linarith
  have hP' := hp.trans hP
  have hQ' := hq.trans hQ
  have hU' := hu.trans hU
  have hV' := hv.trans hV
  rw [expanded,expanded]
  gcongr

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.node_antitone
