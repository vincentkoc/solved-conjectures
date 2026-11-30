import Green3OpenProductIntervals
import Green3FinitePrefixEnvelope

/-! # Endpoint rigidity for the two-interval optimum -/

namespace Green3TwoIntervalRigidity

open Set Green3OpenProductIntervals Green3FinitePrefixEnvelope

theorem endpoints {a b c d : ℝ} (ha : 0≤a) (ab : a<b) (bc : b≤c) (cd : c<d) (one : d≤1)
    (free : ProductFree (Ioo a b ∪ Ioo c d)) :
    b*d≤a ∧ d^2≤c ∧ (d^2≤a ∨ b≤c^2) := by
  have hc := ha.trans (ab.le.trans bc)
  have c1 := cd.le.trans one
  have X : Ioo a b ⊆ Ioo a b ∪ Ioo c d := subset_union_left
  have Y : Ioo c d ⊆ Ioo a b ∪ Ioo c d := subset_union_right
  have ac : a*c≤a := mul_le_of_le_one_right ha c1
  have cc : c*c≤c := mul_le_of_le_one_right hc c1
  refine ⟨(separated free ha hc ab cd ab X Y X).resolve_right (by linarith),?_,?_⟩
  · simpa [sq] using (separated free hc hc cd cd cd Y Y Y).resolve_right (by linarith)
  · simpa [sq] using separated free hc hc cd cd ab Y Y X

theorem profile_two {d : ℝ} (h : 0≤d) : profile 2 d=d-d^2+d^4-d^5 := by
  unfold profile
  field_simp
  <;> ring

theorem stability {a b c d : ℝ} (ha : 0≤a) (ab : a<b) (bc : b≤c) (cd : c<d) (one : d≤1)
    (free : ProductFree (Ioo a b ∪ Ioo c d)) :
    d^4*(1-d) ≤ profile 2 d-((b-a)+(d-c)) ∨
      (b*d≤a ∧ b≤c^2 ∧ d^2≤c ∧
      (a-b*d)+(1-d)*(c^2-b)+(c-d^2)/2 ≤ profile 2 d-((b-a)+(d-c))) := by
  obtain ⟨left,top,alt⟩ := endpoints ha ab bc cd one free
  have dp := ha.trans (ab.le.trans (bc.trans cd.le))
  rw [profile_two dp]
  rcases alt with h|h
  · left
    nlinarith
  · right
    refine ⟨left,h,top,?_⟩
    have cap : (1-d)*(c+d^2) ≤ 1/2 := calc
      _ ≤ (1-d)*(d+d) := mul_le_mul_of_nonneg_left (add_le_add cd.le
        (by nlinarith [mul_nonneg dp (sub_nonneg.mpr one)])) (sub_nonneg.mpr one)
      _ ≤ _ := by nlinarith [sq_nonneg (d-1/2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr top) (sub_nonneg.mpr cap)]

theorem unique_endpoints {a b c d : ℝ} (ha : 0≤a) (ab : a<b) (bc : b≤c) (cd : c<d) (one : d<1)
    (free : ProductFree (Ioo a b ∪ Ioo c d)) (eq : (b-a)+(d-c)=profile 2 d) :
    a=d^5 ∧ b=d^4 ∧ c=d^2 := by
  have dp := ha.trans_lt (ab.trans_le (bc.trans cd.le))
  rcases stability ha ab bc cd one.le free with bad|⟨left,mid,top,h⟩
  · rw [←eq,sub_self] at bad
    exact False.elim ((not_lt_of_ge bad) (mul_pos (pow_pos dp _) (sub_pos.mpr one)))
  · rw [←eq,sub_self] at h
    have mid0 := mul_nonneg (sub_nonneg.mpr one.le) (sub_nonneg.mpr mid)
    have hl : a=b*d := by linarith
    have ht : c=d^2 := by linarith
    have zero : (1-d)*(c^2-b)=0 := by linarith
    have hm : b=c^2 := by rcases mul_eq_zero.mp zero with x|x <;> linarith
    rw [hl,hm,ht]
    constructor <;> [ring; constructor <;> ring]

end Green3TwoIntervalRigidity

#print axioms Green3TwoIntervalRigidity.stability
#print axioms Green3TwoIntervalRigidity.unique_endpoints
