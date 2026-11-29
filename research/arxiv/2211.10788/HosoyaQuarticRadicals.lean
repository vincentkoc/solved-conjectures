import HosoyaQuarticRootTests

/-! Radical coordinates for the common splitting field of the two quartics. -/
namespace Arxiv.«2211.10788».QuarticTests
open Polynomial
noncomputable section

structure Radicals (K : Type*) [Field K] where
  i : K
  u : K
  v : K
  a : K
  b : K
  hi : i^2 = -1
  hu : u^2 = 5
  hv : v^2 = 11
  ha : a^2 = 2+i
  hb : b^2 = 242+77*v

variable {K : Type*} [Field K]

private lemma two_factors (x y : K) :
    quadratic x * quadratic y = biquadratic (-(x+y)) (x*y) := by
  simp [quadratic,biquadratic]
  ring

theorem source_factors (i : K) (hi : i^2 = -1) :
    form K .sourceQuartic = quadratic (2+i) * quadratic (2-i) := by
  rw [two_factors]
  change biquadratic _ _=biquadratic _ _
  congr 1
  · ring
  · linear_combination hi

theorem target_factors (v : K) (hv : v^2=11) :
    form K .targetQuartic = quadratic (242+77*v) * quadratic (242-77*v) := by
  rw [two_factors]
  change biquadratic _ _=biquadratic _ _
  congr 1
  · ring
  · linear_combination 5929*hv

theorem quadratic_root (d x : K) : (quadratic d).IsRoot x ↔ x^2=d := by
  simp [quadratic,IsRoot,sub_eq_zero]

private theorem sqrt_of_splits {d : K} (sp : (quadratic d).Splits) : ∃ x : K, x^2=d := by
  have deg : (quadratic d).natDegree=2 := by unfold quadratic; compute_degree!
  have positive : (quadratic d).natDegree ≠ 0 := deg.trans_ne (by decide)
  obtain ⟨x,hx⟩ := sp.exists_eval_eq_zero (degree_ne_of_natDegree_ne positive)
  exact ⟨x,(quadratic_root d x).mp hx⟩

theorem radicals_exist : Nonempty (Radicals FieldOfTests) := by
  let F := FieldOfTests
  obtain ⟨i,hi⟩ := sqrt_of_splits (K:=F) (d:= -1) (form_splits .imaginary)
  obtain ⟨u,hu⟩ := sqrt_of_splits (K:=F) (d:=5) (form_splits .five)
  obtain ⟨v,hv⟩ := sqrt_of_splits (K:=F) (d:=11) (form_splits .eleven)
  have factor {d : F} {t : Test} (other : F[X]) (e : form F t = quadratic d * other) :
      (quadratic d).Splits := (form_splits t).of_dvd (form_monic F t).ne_zero ⟨other,e⟩
  obtain ⟨a,ha⟩ := sqrt_of_splits (factor _ (source_factors i hi))
  obtain ⟨b,hb⟩ := sqrt_of_splits (factor _ (target_factors v hv))
  exact ⟨⟨i,u,v,a,b,hi,hu,hv,ha,hb⟩⟩

namespace Radicals
variable [CharZero K] (r : Radicals K)

def otherA := r.u/r.a
def productB := 11*r.i*r.u*r.v
def otherB := r.productB/r.b

theorem a_ne : r.a≠0 := by
  intro h
  have ha := r.ha
  rw [h,zero_pow (by decide : 2≠0),eq_comm] at ha
  have hi : r.i = -2 := by linear_combination ha
  have one := r.hi
  rw [hi] at one
  norm_num at one

theorem b_ne : r.b≠0 := by
  intro h
  have hb := r.hb
  rw [h,zero_pow (by decide : 2≠0),eq_comm] at hb
  have zero : (6655:K)=0 := by
    linear_combination -(242-77*r.v)*hb-5929*r.hv
  exact (by norm_num : (6655:K)≠0) zero

theorem otherA_sq : r.otherA^2=2-r.i := by
  rw [otherA,div_pow,r.hu,div_eq_iff (pow_ne_zero _ r.a_ne),r.ha]
  linear_combination r.hi

omit [CharZero K] in
theorem productB_sq : r.productB^2 = -6655 := by
  simp only [productB,mul_pow,r.hi,r.hu,r.hv]
  norm_num

theorem otherB_sq : r.otherB^2=242-77*r.v := by
  rw [otherB,div_pow,r.productB_sq,div_eq_iff (pow_ne_zero _ r.b_ne),r.hb]
  linear_combination 5929*r.hv

theorem source_roots (x : K) :
    (form K .sourceQuartic).IsRoot x ↔
    x=r.a ∨ x= -r.a ∨ x=r.otherA ∨ x= -r.otherA := by
  rw [source_factors r.i r.hi]
  change _ = 0 ↔ _
  rw [eval_mul,mul_eq_zero]
  change ((quadratic _).IsRoot x ∨ (quadratic _).IsRoot x) ↔ _
  rw [quadratic_root,quadratic_root,←r.ha,←r.otherA_sq,sq_eq_sq_iff_eq_or_eq_neg,
    sq_eq_sq_iff_eq_or_eq_neg,or_assoc]

theorem target_roots (x : K) :
    (form K .targetQuartic).IsRoot x ↔
    x=r.b ∨ x= -r.b ∨ x=r.otherB ∨ x= -r.otherB := by
  rw [target_factors r.v r.hv]
  change _ = 0 ↔ _
  rw [eval_mul,mul_eq_zero]
  change ((quadratic _).IsRoot x ∨ (quadratic _).IsRoot x) ↔ _
  rw [quadratic_root,quadratic_root,←r.hb,←r.otherB_sq,sq_eq_sq_iff_eq_or_eq_neg,
    sq_eq_sq_iff_eq_or_eq_neg,or_assoc]

end Radicals
#print axioms radicals_exist
#print axioms Radicals.source_roots
#print axioms Radicals.target_roots
end
end Arxiv.«2211.10788».QuarticTests
