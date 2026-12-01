import BassTraceIdempotentFrobenius
import BassTraceFiniteCycles
import Mathlib.GroupTheory.PGroup

/-! Bounded conjugacy periods, coefficient fields and finite-image vanishing for the original trace. -/

set_option pp.fullNames true

open Function
namespace Arxiv.«math.0703548».PrimeCycles

variable {R G n : Type*} [CommRing R] [Group G] [Fintype n] [DecidableEq n]
variable {p : ℕ} [primeFact : Fact p.Prime] [characteristic : CharP R p]

theorem original_cycle (A : Matrix n n (MonoidAlgebra R G)) (hA : A*A=A) (g : G)
    (nz : matrixHattoriStallingsTraceAt A g ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (rankVector A).support.card ∧ IsConj (g^(p^d)) g ∧
      (matrixHattoriStallingsTraceAt A g)^(p^d) = matrixHattoriStallingsTraceAt A g := by
  have mem : ConjClasses.mk g ∈ (rankVector A).support :=
    Finsupp.mem_support_iff.mpr (by rwa [rankVector_at])
  obtain ⟨d,pos,bound,cycle,val⟩ := bounded_cycle _ (idempotent_transport (p:=p) A hA) mem
  have iter (k : ℕ) (x : G) :
      (classPower p)^[k] (ConjClasses.mk x) = ConjClasses.mk (x^(p^k)) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply,classPower_mk,ih,←pow_mul,pow_succ']
  rw [iter] at cycle
  exact ⟨d,pos,bound,ConjClasses.mk_eq_mk_iff_isConj.mp cycle,by simpa only [rankVector_at] using val⟩

theorem finite_image_vanish {Q : Type*} [Group Q] (q : G →* Q)
    (A : Matrix n n (MonoidAlgebra R G)) (hA : A*A=A) (g : G)
    (finite : IsOfFinOrder (q g)) (bad : p ∣ orderOf (q g)) :
    matrixHattoriStallingsTraceAt A g = 0 := by
  by_contra nz
  obtain ⟨d,pos,_,conj,_⟩ := original_cycle (p:=p) A hA g nz
  have h : IsConj ((q g)^(p^d)) (q g) := by simpa using q.map_isConj conj
  obtain ⟨a,ha⟩ := h
  have order := SemiconjBy.orderOf_eq (a:Q) ha
  have hp : p.Prime := Fact.out
  rw [orderOf_pow' _ (pow_ne_zero _ hp.ne_zero)] at order
  have gcdpos : 0 < (orderOf (q g)).gcd (p^d) := Nat.gcd_pos_of_pos_left _ finite.orderOf_pos
  have big : p ≤ (orderOf (q g)).gcd (p^d) :=
    Nat.le_of_dvd gcdpos (Nat.dvd_gcd bad (dvd_pow_self _ pos.ne'))
  exact (Nat.div_lt_self finite.orderOf_pos (lt_of_lt_of_le hp.one_lt big)).ne order

theorem p_group_image_vanish {Q : Type*} [Group Q] (q : G →* Q) (group_p : IsPGroup p Q)
    (A : Matrix n n (MonoidAlgebra R G)) (hA : A*A=A) (g : G) (detected : q g ≠ 1) :
    matrixHattoriStallingsTraceAt A g = 0 :=
  finite_image_vanish q A hA g (group_p.isOfFinOrder (Fact.out : p.Prime).ne_zero _) (group_p.dvd_orderOf detected)

include primeFact characteristic in
theorem finite_order_bass (A : Matrix n n (MonoidAlgebra R G)) (hA : A*A=A) (g : G)
    (finite : IsOfFinOrder g) (bad : ¬IsUnit (orderOf g : R)) :
    matrixHattoriStallingsTraceAt A g = 0 := by
  have dv : p ∣ orderOf g := by
    by_contra h
    exact bad ((CharP.isUnit_natCast_iff (Fact.out : p.Prime)).mpr h)
  exact finite_image_vanish (p:=p) (MonoidHom.id G) A hA g finite dv

#print axioms Arxiv.«math.0703548».PrimeCycles.original_cycle
#print axioms Arxiv.«math.0703548».PrimeCycles.finite_image_vanish
#print axioms Arxiv.«math.0703548».PrimeCycles.p_group_image_vanish
#print axioms Arxiv.«math.0703548».PrimeCycles.finite_order_bass
end Arxiv.«math.0703548».PrimeCycles
