import CunninghamJonesQuinticRootExpression

/-! Successive vanishing divided differences at four distinct roots. -/
namespace CunninghamChain.QuinticRunge

def fiveVal {K : Type*} [CommRing K] (m a : K) := m+a+a^2+a^3+a^4+a^5
def leftFour {K : Type*} [CommRing K] (a z : K) := z^4-horner id z (rel4 (ringOps K) a)
def leftThree {K : Type*} [CommRing K] (a b z : K) := z^3-horner id z (rel3 (ringOps K) a b)
def leftTwo {K : Type*} [CommRing K] (a b c z : K) := z^2-horner id z (rel2 (ringOps K) a b c)

private theorem first_diff {K : Type*} [CommRing K] (m a z : K) :
    (z-a)*leftFour a z=fiveVal m z-fiveVal m a := by
  simp [leftFour,fiveVal,rel4,ringOps,horner,atInt,atList];ring

private theorem second_diff {K : Type*} [CommRing K] (a b z : K) :
    (z-b)*leftThree a b z=leftFour a z-leftFour a b := by
  simp [leftFour,leftThree,rel4,rel3,ringOps,horner,atInt,atList];ring

private theorem third_diff {K : Type*} [CommRing K] (a b c z : K) :
    (z-c)*leftTwo a b c z=leftThree a b z-leftThree a b c := by
  simp [leftTwo,leftThree,rel2,rel3,ringOps,horner,atInt,atList];ring

theorem divided_relations {K : Type*} [Field K] {m a b c d : K}
    (ha : fiveVal m a=0) (hb : fiveVal m b=0) (hc : fiveVal m c=0) (hd : fiveVal m d=0)
    (ba : b≠a) (ca : c≠a) (da : d≠a) (cb : c≠b) (db : d≠b) (dc : d≠c) :
    m=shiftAt (ringOps K) a ∧ b^4=horner id b (rel4 (ringOps K) a) ∧
    c^3=horner id c (rel3 (ringOps K) a b) ∧ d^2=horner id d (rel2 (ringOps K) a b c) := by
  have q₄ (z : K) (hz : fiveVal m z=0) (ne : z≠a) : leftFour a z=0 :=
    (mul_eq_zero.mp ((first_diff m a z).trans (by rw [hz,ha,sub_self]))).resolve_left (sub_ne_zero.mpr ne)
  have q₃ (z : K) (hz : fiveVal m z=0) (na : z≠a) (nb : z≠b) : leftThree a b z=0 :=
    (mul_eq_zero.mp ((second_diff a b z).trans (by rw [q₄ z hz na,q₄ b hb ba,sub_self]))).resolve_left (sub_ne_zero.mpr nb)
  have q₂ : leftTwo a b c d=0 :=
    (mul_eq_zero.mp ((third_diff a b c d).trans (by rw [q₃ d hd da db,q₃ c hc ca cb,sub_self]))).resolve_left (sub_ne_zero.mpr dc)
  refine ⟨?_,sub_eq_zero.mp (q₄ b hb ba),sub_eq_zero.mp (q₃ c hc ca cb),sub_eq_zero.mp q₂⟩
  simp [shiftAt,atInt,atList,ringOps]
  unfold fiveVal at ha
  linear_combination ha

theorem horner_map {A K : Type*} [CommRing K] (v : A→K) (x : K) (l : List A) :
    horner v x l=horner id x (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [horner,ih]

#print axioms divided_relations
end CunninghamChain.QuinticRunge
