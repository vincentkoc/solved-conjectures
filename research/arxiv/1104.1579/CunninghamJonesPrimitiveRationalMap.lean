import CunninghamJonesPolynomialSubfields
import CunninghamJonesRationalComposition
import CunninghamJonesMorseComposition

/-! The generic one-root extension for a geometric sum has no proper intermediate field. -/
namespace CunninghamChain.JonesMonodromy
open IntermediateField Polynomial
open scoped RatFunc
noncomputable section
variable {K : Type*} [Field K]

theorem polynomial_field_degree (p : K[X]) :
    Module.finrank K⟮algebraMap K[X] K⟮X⟯ p⟯ K⟮X⟯=p.natDegree := by
  rw [RatFunc.finrank_eq_max_natDegree]
  simp

theorem geom_shape (n : ℕ) : (geom K n).Monic ∧ (geom K n).natDegree=n := by
  refine ⟨monic_geom_sum_X (Nat.succ_ne_zero n),?_⟩
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    change (∑ i ∈ Finset.range (n+1+1), (X : K[X])^i).natDegree=n+1
    rw [Finset.sum_range_succ,natDegree_add_eq_right_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X_pow]
    change (geom K n).natDegree<n+1
    omega

theorem no_intermediate_of_indecomposable (p : K[X]) (mon : p.Monic) (deg : 1<p.natDegree)
    (indecomp : ∀ (u v : K[X]), p=u.comp v → u.natDegree≤1 ∨ v.natDegree≤1) :
    K⟮algebraMap K[X] K⟮X⟯ p⟯ ⋖ (⊤ : IntermediateField K K⟮X⟯) := by
  let A := K⟮algebraMap K[X] K⟮X⟯ p⟯
  have rk : Module.finrank A K⟮X⟯=p.natDegree := polynomial_field_degree p
  have : FiniteDimensional A K⟮X⟯ := Module.finite_of_finrank_pos (rk ▸ by omega)
  have proper : A≠⊤ := fun h => by
    have h' := IntermediateField.finrank_eq_one_iff_eq_top.mpr h
    omega
  refine ⟨lt_top_iff_ne_top.mpr proper,?_⟩
  intro E hAE hEt
  have hp := hAE.le (mem_adjoin_simple_self K (algebraMap K[X] K⟮X⟯ p))
  have ebot : E≠⊥ := ne_bot_of_gt (bot_le.trans_lt hAE)
  obtain ⟨v,hv⟩ := luroth_polynomial_generator E ebot p mon (by omega) hp
  obtain ⟨u,hu⟩ := polynomial_composition_of_generator E ebot p v hv hp
  have rel : Module.finrank E K⟮X⟯=v.natDegree := by
    conv_lhs => rw [RatFunc.Luroth.eq_adjoin_generator (E:=E)]
    rw [←hv,polynomial_field_degree]
  have dv : p.natDegree=u.natDegree*v.natDegree := by rw [hu,natDegree_comp]
  rcases indecomp u v hu with h | h
  · exact hAE.ne (IntermediateField.eq_of_le_of_finrank_le' hAE.le (by rw [rk,rel]; nlinarith))
  · have := IntermediateField.finrank_eq_one_iff_eq_top.mp (show Module.finrank E K⟮X⟯=1 by
      rw [rel];by_contra! z;have : v.natDegree=0 := by omega
      rw [this,mul_zero] at dv;omega)
    exact hEt.ne this

theorem geom_function_field_primitive [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 1<n) :
    K⟮algebraMap K[X] K⟮X⟯ (geom K n)⟯ ⋖ (⊤ : IntermediateField K K⟮X⟯) := by
  exact no_intermediate_of_indecomposable _ (geom_shape (K:=K) n).1 (by rw [(geom_shape (K:=K) n).2]; exact hn)
    (geom_indecomposable (by omega))

#print axioms no_intermediate_of_indecomposable
#print axioms geom_function_field_primitive
end
end CunninghamChain.JonesMonodromy
