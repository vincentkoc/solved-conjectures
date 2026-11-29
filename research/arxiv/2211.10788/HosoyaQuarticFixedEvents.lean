import HosoyaQuarticCoordinates

/-! The quadratic and quartic fixed-root tests in five sign coordinates. -/
namespace Arxiv.«2211.10788».QuarticTests
open Polynomial Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

private theorem signed_roots {P : K[X]} (x y : K)
    (roots : ∀ z, P.IsRoot z ↔ z=x ∨ z= -x ∨ z=y ∨ z= -y) (g : Aut K) :
    (∃ z, P.IsRoot z ∧ g z=z) ↔ g x=x ∨ g y=y := by
  constructor
  · rintro ⟨z,hz,e⟩
    rcases (roots z).mp hz with rfl|rfl|rfl|rfl
    · exact Or.inl e
    · exact Or.inl (by simpa only [map_neg,neg_inj] using e)
    · exact Or.inr e
    · exact Or.inr (by simpa only [map_neg,neg_inj] using e)
  · rintro (h|h)
    · exact ⟨x,(roots x).mpr (Or.inl rfl),h⟩
    · exact ⟨y,(roots y).mpr (Or.inr (Or.inr (Or.inl rfl))),h⟩

private theorem pair_test (g : Aut K) {x y : K} (nx : x≠0) (ny : y≠0)
    (sx : g x=x ∨ g x= -x) (sy : g y=y ∨ g y= -y) :
    (g x=x ∨ g y=y) ↔ (g x=x ∨ g (x*y)≠x*y) := by
  rcases sx with h|h <;> rcases sy with k|k <;>
    simp [map_mul,h,k,CharZero.neg_eq_self_iff,nx,ny]

private theorem sign_of_square (g : Aut K) {x c : K} (sq : x^2=c) (fixed : g c=c) :
    g x=x ∨ g x= -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [←map_pow,sq,fixed]

private theorem quad_test (g : Aut K) (t : Test) (d x : K)
    (formEq : form K t=quadratic d) (sq : x^2=d) :
    0 < fixed K (form ℤ t) g ↔ g x=x := by
  rw [fixed_pos_iff]
  constructor
  · rintro ⟨y,hy,eq⟩
    rw [formEq,quadratic_root,←sq,sq_eq_sq_iff_eq_or_eq_neg] at hy
    rcases hy with rfl|rfl
    · exact eq
    · simpa only [map_neg,neg_inj] using eq
  · exact fun h => ⟨x,formEq ▸ (quadratic_root d x).mpr sq,h⟩

namespace Radicals
variable (r : Radicals K) (g : Aut K)

theorem source_test : 0 < fixed K (form ℤ .sourceQuartic) g ↔
    g r.i=r.i ∧ (g r.a=r.a ∨ g r.u≠r.u) := by
  rw [fixed_pos_iff,signed_roots _ _ r.source_roots]
  have necessary : (g r.a=r.a ∨ g r.otherA=r.otherA) → g r.i=r.i := by
    rintro (h|h)
    · have sq := congrArg (fun t : K => t^2) h
      change (g r.a)^2=r.a^2 at sq
      rw [←map_pow,r.ha,map_add,map_ofNat] at sq
      exact add_left_cancel sq
    · have sq := congrArg (fun t : K => t^2) h
      change (g r.otherA)^2=r.otherA^2 at sq
      rw [←map_pow,r.otherA_sq,map_sub,map_ofNat] at sq
      linear_combination -sq
  by_cases hi : g r.i=r.i
  · have prod : r.a*r.otherA=r.u := by unfold otherA; field_simp [r.a_ne]
    have u0 : r.u≠0 := r.reference_ne g 1
    have other : r.otherA≠0 := div_ne_zero u0 r.a_ne
    rw [and_iff_right hi,← prod]
    apply pair_test g r.a_ne other
    · exact sign_of_square g r.ha (by rw [map_add,map_ofNat,hi])
    · exact sign_of_square g r.otherA_sq (by rw [map_sub,map_ofNat,hi])
  · simp [hi,mt necessary hi]

theorem target_test : 0 < fixed K (form ℤ .targetQuartic) g ↔
    g r.v=r.v ∧ (g r.b=r.b ∨ g r.productB≠r.productB) := by
  rw [fixed_pos_iff,signed_roots _ _ r.target_roots]
  have necessary : (g r.b=r.b ∨ g r.otherB=r.otherB) → g r.v=r.v := by
    rintro (h|h)
    · have sq := congrArg (fun t : K => t^2) h
      change (g r.b)^2=r.b^2 at sq
      rw [←map_pow,r.hb,map_add,map_mul,map_ofNat,map_ofNat] at sq
      exact mul_left_cancel₀ (by norm_num : (77:K)≠0) (add_left_cancel sq)
    · have sq := congrArg (fun t : K => t^2) h
      change (g r.otherB)^2=r.otherB^2 at sq
      rw [←map_pow,r.otherB_sq,map_sub,map_mul,map_ofNat,map_ofNat] at sq
      apply mul_left_cancel₀ (by norm_num : (77:K)≠0)
      linear_combination -sq
  by_cases hv : g r.v=r.v
  · have prod : r.b*r.otherB=r.productB := by unfold otherB; field_simp [r.b_ne]
    have nonzero : r.productB≠0 := by
      intro z; have h := r.productB_sq; rw [z] at h; norm_num at h
    have other : r.otherB≠0 := div_ne_zero nonzero r.b_ne
    rw [and_iff_right hv,←prod]
    apply pair_test g r.b_ne other
    · exact sign_of_square g r.hb (by rw [map_add,map_mul,map_ofNat,map_ofNat,hv])
    · exact sign_of_square g r.otherB_sq (by rw [map_sub,map_mul,map_ofNat,map_ofNat,hv])
  · simp [hv,mt necessary hv]

private theorem fixes_product (hi : g r.i=r.i) (hv : g r.v=r.v) :
    g r.productB=r.productB ↔ g r.u=r.u := by
  have ni : r.i≠0 := r.reference_ne g 0
  have nv : r.v≠0 := r.reference_ne g 2
  simp [productB,map_mul,map_ofNat,hi,hv,ni,nv]

end Radicals

def quadraticEvent (v : Test → ℕ) : Bool := decide (0<v .imaginary ∧ v .eleven=0)
def quarticEvent (v : Test → ℕ) : Bool := decide (0<v .sourceQuartic ∧ v .targetQuartic=0)
def quadraticBits (s : Fin 5 → Bool) : Bool := s 0 && !(s 2)
def quarticBits (s : Fin 5 → Bool) : Bool :=
  s 0 && (s 3 || !(s 1)) && (!(s 2) || (s 1 && !(s 4)))

theorem sign_events (r : Radicals K) (g : Aut K) :
    quadraticEvent (fun t => fixed K (form ℤ t) g) = quadraticBits (r.bits g) ∧
    quarticEvent (fun t => fixed K (form ℤ t) g) = quarticBits (r.bits g) := by
  have im := quad_test g .imaginary (-1) r.i rfl r.hi
  have el := quad_test g .eleven 11 r.v rfl r.hv
  have neg (n : ℕ) : n=0 ↔ ¬0<n := by omega
  constructor
  · simp only [quadraticEvent,quadraticBits,neg,im,el]
    change _ = (decide (g r.i=r.i) && !(decide (g r.v=r.v)))
    simp
  · simp only [quarticEvent,quarticBits,neg,r.source_test g,r.target_test g]
    change _ = (decide (g r.i=r.i) &&
      (decide (g r.a=if g r.i=r.i then r.a else r.otherA) || !(decide (g r.u=r.u))) &&
      (!(decide (g r.v=r.v)) ||
        (decide (g r.u=r.u) && !(decide (g r.b=if g r.v=r.v then r.b else r.otherB)))))
    by_cases hi : g r.i=r.i <;> by_cases hv : g r.v=r.v
    · simp [hi,hv,r.fixes_product g hi hv,Bool.and_comm]
    · simp [hi,hv]
    · simp [hi]
    · simp [hi]

#print axioms sign_events
end
end Arxiv.«2211.10788».QuarticTests
