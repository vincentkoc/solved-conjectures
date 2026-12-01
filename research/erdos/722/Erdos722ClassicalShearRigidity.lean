import Erdos722PairedSectionColumns

/-! Equality of ordinary circles determines the scaling of a classical chart
and then the coefficient of its horizontal quadratic term. -/
namespace Erdos722.InversivePacking
open Finset Polynomial OvoidSections
open scoped Polynomial Classical
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

omit [CharP K 2] [Fintype K] in
theorem leading_vanish {B : Finset (Label K)} {e : ℕ} (enough : e<(columns B).card)
    (a : K) (P : K[X]) (low : P.natDegree<e)
    (vanish : ∀ x∈columns B,a*x^e+P.eval x=0) : a=0 := by
  by_contra anz
  have lead : (C a*X^e).natDegree=e := by rw [natDegree_C_mul anz];simp
  have deg : (C a*X^e+P).natDegree=e := (natDegree_add_eq_left_of_natDegree_lt (low.trans_eq lead.symm)).trans lead
  have zero := zero_on_columns enough (C a*X^e+P) deg.le (by simpa using vanish)
  rw [zero,natDegree_zero] at deg
  omega

theorem classical_rigid {s t : Kˣ} {u v : K} {B : Finset (Label K)} (bf : none∉B)
    (large : 4<B.card) (first : circle (pulled classicalNorm s u) B)
    (second : circle (pulled classicalNorm t v) B) : s=t ∧ coefficient u=coefficient v := by
  obtain ⟨a,b,c,old⟩ := normalized_classical s u first bf
  obtain ⟨d,e,f,new⟩ := normalized_classical t v second bf
  have cnt := count_columns bf _ _ (fun x y hit ↦ (old x y).mp hit)
  have enough : 2<(columns B).card := by omega
  let φ := frobenius K 2
  have eigen (w : K) (nw : w≠0) : ∃ z : K,z≠0 ∧ φ z=w*z := ⟨w,nw,pow_two w⟩
  have onrow (x : K) (hx : x∈columns B) :
      (s:K)⁻¹*x+b=(t:K)⁻¹*x+e ∧ coefficient u/(s:K)^2*x^2+a*x+c=coefficient v/(t:K)^2*x^2+d*x+f := by
    obtain ⟨y,hy⟩ := (mem_columns x).mp hx
    exact same_row φ eigen ((old x y).mp hy) (fun z ↦ (old x z).symm.trans (new x z))
  obtain ⟨slopes,_⟩ := affine_coefficients (by omega : 1<(columns B).card) (fun x h ↦ (onrow x h).1)
  have st : s=t := Units.ext (inv_injective slopes)
  subst t
  let P : K[X] := C (a-d)*X+C (c-f)
  have vanish (x : K) (hx : x∈columns B) :
      (coefficient u/(s:K)^2-coefficient v/(s:K)^2)*x^2+P.eval x=0 := by
    have h := (onrow x hx).2
    simp only [P,eval_add,eval_mul,eval_C,eval_X]
    linear_combination h
  have eq := leading_vanish enough _ P ((affine_poly_degree (a-d) (c-f)).trans_lt (by decide)) vanish
  exact ⟨rfl,(div_left_inj' (pow_ne_zero _ s.ne_zero)).mp (sub_eq_zero.mp eq)⟩

#print axioms leading_vanish
#print axioms classical_rigid
end Erdos722.InversivePacking
