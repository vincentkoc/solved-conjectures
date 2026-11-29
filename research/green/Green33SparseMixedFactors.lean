import Green33SignedMixedSurpluses
import Green33SparseSurplusCriterion

/-! A factor with small nonzero overlaps in a near factorization forces
the mixed difference counts to be exact translates of the mixed sum counts. -/
namespace Green33SparseReflection
open Finset Green33TranslateOverlap Green33BipartiteEnergy
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem mixed_translate (A C:Finset G) (full:A+C=univ)
    (size:(candidateCenters (surplus A C) (surplus A (-C))).card.choose 2*maxDifference C<C.card) :
    ∃ t:G,∀ z,mixed A (-C) (z-t)=mixed A C z := by
  obtain ⟨t,h⟩:=sparse_translate C _ _ (surplus_nonnegative A C full) (surplus_energy A C)
    (surplus_associates A C) size
  refine ⟨t,fun z=>?_⟩
  have eq:=h z
  dsimp only [surplus] at eq
  omega

omit [AddCommGroup G] [DecidableEq G] in
private theorem positive_square (f:G→ℤ):
    ((positiveSites f).card:ℤ)≤∑ z:G,f z^2:=by
  have h:=sum_le_sum (s:=univ) (f:=fun z=>if 0<f z then (1:ℤ) else 0) (g:=fun z=>f z^2) (fun z _=>by
    by_cases pos:0<f z
    · rw [if_pos pos];nlinarith only [mul_nonneg (show 0≤f z-1 by omega) (show 0≤f z+1 by omega)]
    rw [if_neg pos];exact sq_nonneg _)
  simpa [positiveSites] using h

theorem center_budget (A C:Finset G) (full:A+C=univ) (e:ℕ) (size:A.card*C.card=Fintype.card G+e) :
    (candidateCenters (surplus A C) (surplus A (-C))).card≤e^3 := by
  let E:=surplus A C
  let F:=surplus A (-C)
  have non:=surplus_nonnegative A C full
  have mass:(∑ z,E z)=(e:ℤ):=surplus_mass A C e size
  have emax (z:G):E z≤e:=mass ▸ single_le_sum (s:=univ) (f:=E) (fun x _=>non x) (mem_univ z)
  have squares:(∑ z,E z^2)≤(e:ℤ)^2:=calc
    _≤∑ z,E z*(e:ℤ):=sum_le_sum (fun z _=>by rw [sq];exact mul_le_mul_of_nonneg_left (emax z) (non z))
    _=_:=by rw [←sum_mul,mass,sq]
  have p:((positiveSites E).card:ℤ)≤e:=by
    have le:=sum_le_sum (s:=univ) (f:=fun z=>if 0<E z then (1:ℤ) else 0) (g:=E) (fun z _=>by
      by_cases hz:0<E z
      · rw [if_pos hz];omega
      rw [if_neg hz];exact non z)
    rw [mass] at le
    simpa [positiveSites] using le
  have q:((positiveSites F).card:ℤ)≤(e:ℤ)^2:=(positive_square F).trans ((surplus_energy A C) ▸ squares)
  have p':(positiveSites E).card≤e:=by exact_mod_cast p
  have q':(positiveSites F).card≤e^2:=by exact_mod_cast q
  calc
    _≤(positiveSites E).card*(positiveSites F).card:=card_sub_le
    _≤e*e^2:=Nat.mul_le_mul p' q'
    _=_:=by ring

theorem small_surplus_translate (A C:Finset G) (full:A+C=univ) (e:ℕ)
    (size:A.card*C.card=Fintype.card G+e) (few:(e^3).choose 2*maxDifference C<C.card):
    ∃ t:G,∀ z,mixed A (-C) (z-t)=mixed A C z := by
  apply mixed_translate A C full
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (center_budget A C full e size))) few

#print axioms mixed_translate
#print axioms center_budget
#print axioms small_surplus_translate
end Green33SparseReflection
