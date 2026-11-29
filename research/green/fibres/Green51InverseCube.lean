import Green51InverseSlices

/-! # Two extra binary coordinates cover every derivative -/

namespace Green51FibreGraphs
open scoped Classical
theorem inverse_cube_complete (m n : ℕ) (large : 2 ≤ m) (room : m+2 ≤ n) :
    ∃ f : Cube n → Cube m, Complete f := by
  classical
  let K := GaloisField 2 m
  letI : Fintype K := Fintype.ofFinite _
  have dm : Module.finrank F K = m := GaloisField.finrank 2 (by omega)
  have card : Fintype.card K = 2^m := by rw [Module.card_eq_pow_finrank (K := F), dm]; simp [F]
  have at_least : 4 ≤ Fintype.card K := by rw [card]; exact Nat.pow_le_pow_right (show 0 < 2 by decide) large
  obtain ⟨b, mb⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({0, 1}:Finset K)) (t := Finset.univ) (by
    have h := Finset.card_insert_le 0 ({1}:Finset K); simp only [Finset.card_singleton, Finset.card_univ] at h ⊢; omega)
  have bn : b ≠ 0 := fun e => mb.2 (by simp [e])
  have bo : b ≠ 1 := fun e => mb.2 (by simp [e])
  have bc : 1+b ≠ 0 := fun e => bo (add_left_cancel (e.trans (CharTwo.add_self_eq_zero (1 : K)).symm))
  let Q := Algebra.trace F K
  have image (z : K) (hz : Q z = 0) : ∃ y : K, y^2+y = z := (Green51GoldForms.absolute_trace_test.2 z).mp hz
  let E := (K×TwoLabels)×Cube (n-(m+2))
  let a : Cube n ≃ₗ[F] E := LinearEquiv.ofFinrankEq _ _ (by
    simp only [E, Cube, TwoLabels, Module.finrank_prod, Module.finrank_fin_fun, dm]
    simp [F] <;> omega)
  let b':K ≃ₗ[F] Cube m := LinearEquiv.ofFinrankEq _ _ (by simpa [Cube] using dm)
  exact ⟨_, complete_transport (pad_complete (V := Cube (n-(m+2))) (inverse_complete Q image b bn bc)) a b'⟩
end Green51FibreGraphs

#print axioms Green51FibreGraphs.inverse_cube_complete
