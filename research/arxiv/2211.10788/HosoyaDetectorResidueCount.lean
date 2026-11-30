import HosoyaDetectorCharacterSums

/-! Count simultaneous quadratic nonresidues for the two signed Pell discriminants. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Finset
open scoped Classical
noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def detectedResidues (a b : F) := univ.filter fun x : F =>
  quadraticChar F (a*x^2+b) = -1 ∧ quadraticChar F (a*x^2-b) = -1

private theorem root_weight (odd : ringChar F ≠ 2) (r : F) (c : ℤ) :
    (∑ x : F, if x^2=r then c else 0) = (quadraticChar F r+1)*c := by
  rw [←sum_filter]
  have eq : univ.filter (fun x : F => x^2=r) = {x : F | x^2=r}.toFinset := by ext; simp
  rw [eq,sum_const,nsmul_eq_mul,quadraticChar_card_sqrts odd]

private theorem point_weight (odd : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : F) :
    (1-quadraticChar F (a*x^2+b))*(1-quadraticChar F (a*x^2-b)) =
    (if x ∈ detectedResidues a b then 4 else 0) +
    (if x^2=(-b)/a then 1-quadraticChar F (-(2*b)) else 0) +
    (if x^2=b/a then 1-quadraticChar F (2*b) else 0) := by
  have two : (2:F) ≠ 0 := Ring.two_ne_zero odd
  have right : x^2=b/a ↔ a*x^2-b=0 := by rw [eq_div_iff ha,mul_comm,sub_eq_zero]
  have left : x^2=(-b)/a ↔ a*x^2+b=0 := by rw [eq_div_iff ha,mul_comm]; constructor <;> intro h <;> linear_combination h
  simp only [left,right]
  by_cases l : a*x^2+b=0
  · have v : a*x^2-b= -(2*b) := by linear_combination l
    simp [detectedResidues,l,v,neg_ne_zero.mpr (mul_ne_zero two hb)]
  by_cases r : a*x^2-b=0
  · have v : a*x^2+b=2*b := by linear_combination r
    simp [detectedResidues,r,v,mul_ne_zero two hb]
  rcases quadraticChar_dichotomy l with h|h <;> rcases quadraticChar_dichotomy r with k|k <;>
    (simp only [detectedResidues,mem_filter,mem_univ,true_and,h,k,if_neg l,if_neg r]; norm_num)

/-- The constant term cancels. Only the square classes of a and 2a affect the count. -/
theorem detected_card (odd : ringChar F ≠ 2) (minus : quadraticChar F (-1) = -1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    4*((detectedResidues a b).card:ℤ) =
      Fintype.card F - 3 + 2*quadraticChar F a + 2*quadraticChar F (2*a) := by
  have neg (u : F) : quadraticChar F (-u) = -(quadraticChar F u) := by
    rw [←neg_one_mul u,map_mul,minus,neg_one_mul]
  have mult : quadraticChar F (b/a)*quadraticChar F (2*b) = quadraticChar F (2*a) := by
    have e : b/a*(2*b)=(2*a)*(b/a)^2 := by field_simp
    rw [←map_mul,e,map_mul,quadraticChar_sq_one' (div_ne_zero hb ha),mul_one]
  have total := sum_congr (s₁:=univ) rfl (fun (x:F) _ => point_weight odd ha hb x)
  have expand (x:F) : (1-quadraticChar F (a*x^2+b))*(1-quadraticChar F (a*x^2-b)) =
      1-quadraticChar F (a*x^2+b)-quadraticChar F (a*x^2-b)+
        quadraticChar F (a*x^2+b)*quadraticChar F (a*x^2-b) := by ring
  simp_rw [expand] at total
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at total
  have s := scaled_quadratic odd (a:=a) (b:=-b) ha (neg_ne_zero.mpr hb)
  simp only [←sub_eq_add_neg] at s
  rw [scaled_quadratic odd ha hb,s,signed_pair_sum odd minus ha hb,
    root_weight odd,root_weight odd,neg_div,neg,neg] at total
  have count : (∑ x : F, if x ∈ detectedResidues a b then (4:ℤ) else 0)=
      (detectedResidues a b).card*4 := by simp
  rw [count] at total
  linarith only [total,mult]

#print axioms detected_card
end
end Arxiv.«2211.10788».HosoyaDetectorSieve
