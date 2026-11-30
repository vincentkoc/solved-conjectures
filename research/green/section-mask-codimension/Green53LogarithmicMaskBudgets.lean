import Green53SectionEntropyBound
import Green53AdmissibleRadii

/-! # Admission of radii with K minus one in the exponent -/

open scoped Pointwise

open Green53BasisHoles Green53ExactMedianCaps Green53GrowingRadiusCodimension
namespace Green53SectionMaskCodimension

def section_scale (K : ℕ) := max (2*K*(4+2*K^2)) (cap_scale K)

theorem section_budget {K n s : ℕ} (hk : 2≤K) (hs : 3≤ s)
    (schedule : section_scale K*2^((K-1)*s)≤n) :
    let d := codimension_budget K s-1
    s≤n/cap_scale K ∧ d+1≤n ∧ 2*(K*(2+(d*d+s*(s+1)*2^(d-s))))≤n := by
  let d := codimension_budget K s-1
  let X := 2^((K-1)*s)
  have room : d≤codimension_budget K s := Nat.sub_le ..
  have ds : d≤K*s := room.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have sx : s≤(K-1)*s := Nat.le_mul_of_pos_left _ (by omega)
  have pow : 2^s≤X := Nat.pow_le_pow_right (by decide) sx
  have high : s≤X := (Nat.lt_two_pow_self (n:=s)).le.trans pow
  have positive : 0<X := by dsimp [X]; positivity
  have card : 0<cap_scale K := by unfold cap_scale Green53BasisHoles.hole_scale; positivity
  have cap : s*cap_scale K≤n := by
    simpa only [Nat.mul_comm s] using (Nat.mul_le_mul (le_max_right (2*K*(4+2*K^2)) _) high).trans schedule
  have frame : 2*K*(4+2*K^2)*X≤n := (Nat.mul_le_mul_right X (le_max_left ..)).trans schedule
  have size : s*s≤2*X := (Nat.mul_le_mul_left s (Nat.le_succ s)).trans
    ((adjacent_exponential s).trans (Nat.mul_le_mul_left 2 pow))
  have dd : d*d≤(2*K^2)*X := by
    have bound := Nat.mul_le_mul ds ds
    have cut := Nat.mul_le_mul_left (K^2) size
    nlinarith only [bound,cut]
  have table : s*(s+1)*2^(d-s)≤2*X := table_entropy hk hs room
  have weight : 2+(d*d+s*(s+1)*2^(d-s))≤(4+2*K^2)*X := by nlinarith only [dd,table,positive]
  have total : 2*(K*(2+(d*d+s*(s+1)*2^(d-s))))≤n := by
    have h := Nat.mul_le_mul_left (2*K) weight
    nlinarith only [h,frame]
  have slot : d+1≤2+(d*d+s*(s+1)*2^(d-s)) := by have h := Nat.le_mul_self d; omega
  have base := Nat.le_mul_of_pos_left (2+(d*d+s*(s+1)*2^(d-s))) (show 0<K by omega)
  exact ⟨(Nat.le_div_iff_mul_le card).mpr cap,by omega,total⟩

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.section_scale
#print axioms Green53SectionMaskCodimension.section_budget
