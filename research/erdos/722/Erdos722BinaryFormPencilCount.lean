import Erdos722FourPointCoefficientCoset

/-! Count elliptic binary quadratic forms subject to one linear incidence condition. -/
namespace Erdos722.EllipsePencil
open Finset InversivePacking
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable section

def lineForms (a b e : K) : Finset (K×K) :=
  univ.filter fun w ↦ w.1*w.2∈coefficients K ∧ a*w.1+b*w.2=e

theorem square_onto (v : K) : ∃ r : K, r^2=v := by
  apply (Finite.surjective_of_injective (f:=fun x : K ↦ x^2) ?_) v
  intro x y h
  change x^2=y^2 at h
  have H : (x+y)^2=0 := by rw [add_sq,h];ring_nf;reduce_mod_char!
  exact (OvoidSections.char_two_balance _ _).mp ((sq_eq_zero_iff).mp H)

theorem line_forms_right {a b e : K} (hb : b≠0) (sep : e^2≠a*b) :
    2*(lineForms a b e).card=Fintype.card K := by
  obtain ⟨r,hr⟩ := square_onto (a/b)
  have nz : e/b+r≠0 := by
    intro h
    have eq := (OvoidSections.char_two_balance _ _).mp h
    rw [←eq] at hr
    apply sep
    field_simp [hb] at hr
    linear_combination hr
  let f : K ↪ K×K := ⟨fun x ↦ (x,(e-a*x)/b),fun _ _ eq ↦ congrArg Prod.fst eq⟩
  have prod (x : K) : x*((e-a*x)/b)=a/b*x^2+e/b*x := by
    field_simp
    ring_nf
    reduce_mod_char!
  have eq : lineForms a b e=(univ.filter fun x : K ↦ a/b*x^2+e/b*x∈coefficients K).map f := by
    ext ⟨x,y⟩
    simp only [lineForms,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · rintro ⟨inc,lin⟩
      have ey : y=(e-a*x)/b := (eq_div_iff hb).mpr (by linear_combination lin)
      refine ⟨x,?_,?_⟩
      · rw [←prod,←ey];exact inc
      · change (x,(e-a*x)/b)=(x,y)
        rw [ey]
    · rintro ⟨v,hv,hit⟩
      change (v,(e-a*v)/b)=(x,y) at hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
      refine ⟨by rwa [prod],?_⟩
      field_simp
      ring
  rw [eq,card_map]
  exact quadratic_count hr nz

theorem line_forms_count {a b e : K} (active : a≠0 ∨ b≠0) (sep : e^2≠a*b) :
    2*(lineForms a b e).card=Fintype.card K := by
  rcases active with ha|hb
  · let f : K×K ≃ K×K := Equiv.prodComm K K
    have eq : (lineForms a b e).map f.toEmbedding=lineForms b a e := by
      ext ⟨x,y⟩
      simp [lineForms,f,mul_comm,add_comm]
    rw [←card_map f.toEmbedding,eq]
    exact line_forms_right ha (by rwa [mul_comm b a])
  · exact line_forms_right hb sep

#print axioms lineForms
#print axioms square_onto
#print axioms line_forms_right
#print axioms line_forms_count
end
end Erdos722.EllipsePencil
