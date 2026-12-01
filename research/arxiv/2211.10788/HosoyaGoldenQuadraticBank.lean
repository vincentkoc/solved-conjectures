import Mathlib

/-! A bank of quadratic factors with distinct coefficient ratios is separable. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open Polynomial
noncomputable section
variable {K : Type*} [Field K] {ι : Type*}

def quad (a b : K) : K[X] := C a*X^2+C b

theorem quad_degree {a b : K} (an : a≠0) : (quad a b).natDegree=2 := by
  have less : (C b).natDegree<(C a*X^2).natDegree := by simp [natDegree_C_mul_X_pow _ _ an]
  rw [quad,natDegree_add_eq_left_of_natDegree_lt less,natDegree_C_mul_X_pow _ _ an]

theorem quad_lc {a b : K} (an : a≠0) : (quad a b).leadingCoeff=a := by
  have less : (C b).natDegree<(C a*X^2).natDegree := by simp [natDegree_C_mul_X_pow _ _ an]
  simp [quad,leadingCoeff_add_of_degree_lt' (degree_lt_degree less)]

theorem quad_coprime {a b c d : K} (ne : a*d-c*b≠0) : IsCoprime (quad a b) (quad c d) := by
  let v := a*d-c*b
  have id : C a*quad c d-C c*quad a b=C v := by
    simp only [quad,v,map_sub,map_mul]
    ring
  refine ⟨-(C v⁻¹)*C c,C v⁻¹*C a,?_⟩
  calc
    _ = C v⁻¹*(C a*quad c d-C c*quad a b) := by ring
    _ = 1 := by rw [id,←map_mul,inv_mul_cancel₀ ne,map_one]

theorem quad_separable [CharZero K] {a b : K} (an : a≠0) (bn : b≠0) :
    (quad a b).Separable := by
  have unit : IsUnit (C a) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr an)
  have f : quad a b = C a*(X^2-C (-b/a)) := by
    simp only [quad,mul_sub,←map_mul]
    congr 1
    rw [show a*(-b/a)= -b by field_simp,map_neg]
    ring
  rw [f]
  apply ((separable_C _).mpr (isUnit_iff_ne_zero.mpr an)).mul
    (separable_X_pow_sub_C _ (by norm_num : (2:K)≠0) (div_ne_zero (neg_ne_zero.mpr bn) an))
  obtain ⟨u,hu⟩ := unit
  exact ⟨↑u⁻¹,0,by simp [←hu]⟩

def bankPoly (A : Finset ι) (a b : ι → K) := ∏ i ∈ A,quad (a i) (b i)

theorem bank_degree (A : Finset ι) (a b : ι → K) (an : ∀ i∈A,a i≠0) :
    (bankPoly A a b).natDegree=2*A.card := by
  have non (i) (hi : i∈A) : quad (a i) (b i)≠0 := by
    intro z
    have hd := quad_degree (b:=b i) (an i hi)
    simp [z] at hd
  rw [bankPoly,natDegree_prod _ _ non]
  simp [Finset.sum_congr rfl (fun i hi => quad_degree (b:=b i) (an i hi)),Nat.mul_comm]

theorem bank_lc (A : Finset ι) (a b : ι → K) (an : ∀ i∈A,a i≠0) :
    (bankPoly A a b).leadingCoeff=∏ i∈A,a i := by
  rw [bankPoly,leadingCoeff_prod]
  exact Finset.prod_congr rfl (fun i hi => quad_lc (an i hi))

theorem bank_nonsquare [CharZero K] (A : Finset ι) (non : A.Nonempty)
    (a b : ι → K) (an : ∀ i∈A,a i≠0) (bn : ∀ i∈A,b i≠0)
    (sep : ∀ i∈A,∀ j∈A,i≠j → a i*b j-a j*b i≠0) :
    ∀ q : K[X], bankPoly A a b≠q^2 := by
  have sepBank : (bankPoly A a b).Separable := separable_prod'
    (fun i hi j hj ij => quad_coprime (sep i hi j hj ij))
    (fun i hi => quad_separable (an i hi) (bn i hi))
  intro q eq
  have unit := sepBank.squarefree q (by rw [eq,pow_two])
  have ht := bank_degree A a b an
  rw [eq,natDegree_pow,natDegree_eq_zero_of_isUnit unit] at ht
  have := Finset.card_pos.mpr non
  omega

#print axioms bank_nonsquare
end
end Arxiv.«2211.10788».HosoyaMixedRank
