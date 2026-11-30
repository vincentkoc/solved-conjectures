import Green39TwoShortSelections
import Green39SparseSumFibres
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Every small-sumset cover has a short two-set description -/

open Finset Green39TwoShortSelections Green39SparseSumFibres
open scoped Pointwise Classical

namespace Green39SumsetCompression

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

omit [Fintype G] in
theorem cross_square (T S : Finset G) : (S+S).card*T.card ≤ (T+S).card^2 := by
  by_cases empty : T=∅
  · simp [empty]
  have tp := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have nz : (T.card:ℚ≥0) ≠ 0 := by exact_mod_cast tp.ne'
  have bound := pluennecke_ruzsa_inequality_nsmul_add (nonempty_iff_ne_empty.mpr empty) S 2
  simp only [two_nsmul] at bound
  field_simp [nz] at bound
  exact_mod_cast bound

theorem compress (A S T : Finset G) {L M r s v : ℕ} (cov : A+T=univ) (sp : sparse A L)
    (large : L*(T+S).card^2 < M^2*T.card) (fit : r ≤ T.card)
    (first : Fintype.card G*T.card.choose r*(M*r)^s < S.card^s)
    (second : Fintype.card G*(T.card-r)^v < T.card^v) :
    ∃ U ⊆ S, ∃ V ⊆ T, U.card ≤ s ∧ V.card ≤ v ∧
      A+(U+V)=univ ∧ (U+V).card ≤ (T+S).card := by
  classical
  have choices (x t : G) : ∃ z ∈ T, x-t-z ∈ A := by
    have h : x-t ∈ A+T := by rw [cov];exact mem_univ _
    obtain ⟨a,ha,z,hz,eq⟩ := mem_add.mp h
    refine ⟨z,hz,?_⟩
    rwa [←eq,add_sub_cancel_right]
  choose f ht good using choices
  have mass : L*(S+S).card < M^2 := by
    have h := (Nat.mul_le_mul_left L (cross_square T S)).trans_lt large
    rw [←Nat.mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have small (x : G) (_ : x ∈ (univ : Finset G)) (z : G) (_ : z ∈ T) :
      (S.filter fun t => f x t=z).card ≤ M := by
    apply fibre_card A S _ (x-z) sp (filter_subset ..) _ mass
    intro t h
    have h' := good x t
    rw [(mem_filter.mp h).2] at h'
    rwa [sub_right_comm]
  obtain ⟨U,ut,V,vt,uc,vc,all⟩ := select_two S T (univ : Finset G) f
    (fun x _ t _ => ht x t) small fit (by simpa using first) (by simpa using second)
  refine ⟨U,ut,V,vt,uc,vc,eq_univ_of_forall ?_,by rw [add_comm T S];exact card_le_card (add_subset_add ut vt)⟩
  intro x
  obtain ⟨u,hu,fu⟩ := all x (mem_univ _)
  exact mem_add.mpr ⟨x-u-f x u,good x u,u+f x u,mem_add.mpr ⟨u,hu,_,fu,rfl⟩,by abel⟩

#print axioms cross_square
#print axioms compress

end Green39SumsetCompression
