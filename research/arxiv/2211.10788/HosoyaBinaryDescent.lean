import HosoyaBinaryEndpoints

/-! Descending the roots and amplitudes of a rational binary factor. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
noncomputable section
variable {K : Type*} [Field K]

private theorem root_from_square (F : Subfield K) {r z : K} (hz : z∈F)
    (h : r^2=z^2) : r∈F := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · simpa [h] using hz
  · rw [h]; exact F.neg_mem hz

/-- When the root ratio belongs to the ground field, a nonzero rational trace
puts both roots and both amplitudes in that field. -/
theorem descend_binary (F : Subfield K) {a b A B : K}
    (ab : a≠b) (an : a≠ -b) (b0 : b≠0)
    (ratio : a/b∈F) (trace : a+b∈F) (h0 : A+B∈F) (h1 : A*a+B*b∈F) :
    A∈F ∧ B∈F := by
  have plus : a+b ≠ 0 := fun z => an (eq_neg_of_add_eq_zero_left z)
  have bval : (a+b)/(a/b+1)=b := by field_simp [b0,plus]
  have hb : b∈F := bval ▸ F.div_mem trace (F.add_mem ratio F.one_mem)
  have ha : a∈F := by simpa using F.sub_mem trace hb
  have e : ((A*a+B*b)-(A+B)*b)/(a-b)=A := by field_simp [sub_ne_zero.mpr ab]; ring
  have hA : A∈F := e ▸ F.div_mem (F.sub_mem h1 (F.mul_mem h0 hb)) (F.sub_mem ha hb)
  exact ⟨hA,by simpa using F.sub_mem h0 hA⟩

/-- In a product with aligned endpoint frequencies, a square root for their ratio
in the ground field forces one for the negative ratio of their amplitudes. -/
theorem endpoint_square (F : Subfield K) {a b c d A B C D : K}
    (ab : a≠b) (an : a≠ -b) (b0 : b≠0) (d0 : d≠0)
    (B0 : B≠0) (D0 : D≠0) (mix : a*d=b*c) (cancel : A*D+B*C=0)
    (trace : a+b∈F) (h0 : A+B∈F) (h1 : A*a+B*b∈F)
    (sq : ∃ z∈F, z^2=(a*c)/(b*d)) : ∃ z∈F, z^2= -(A*C/(B*D)) := by
  obtain ⟨z,hz,sq⟩ := sq
  have same : c = a*d/b := by field_simp; linear_combination -mix
  have rat : (a/b)^2=z^2 := by rw [sq,same]; field_simp
  obtain ⟨hA,hB⟩ := descend_binary F ab an b0 (root_from_square F hz rat) trace h0 h1
  refine ⟨A/B,F.div_mem hA hB,?_⟩
  field_simp
  linear_combination A*cancel

#print axioms descend_binary
#print axioms endpoint_square
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
