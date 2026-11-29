import Green53AdaptiveBasisDictionary
import Green53DyadicBasisThreshold
import Green53BasisHoleComplements

/-! # Uniformly choosing any subset of the available indices and every centre -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53GrowingBasisCovers
open scoped Classical
local notation "F" => ZMod 2

theorem selected_flats {K L n Q : ℕ} (b : Fin L → Frame n)
    (good : all_selections K (uniform_hole Q) b) (S : Finset (Fin L)) (small : S.card≤K)
    (enough : K≤L) : ∃ H : Submodule F (Cube n), n≤2*(Q*Q)*Module.finrank F H ∧
      ∀ c : Fin L → Cube n, ∃ x : Cube n, ∀ h∈H, ∀ j∈S, n/2+n/Q<hammingDist (b j (x+h)) (b j (c j)) := by
  classical
  obtain ⟨U,inc,_,size⟩ := exists_subsuperset_card_eq (subset_univ S) small (by simpa using enough)
  let e : Fin K ≃ U := (Fintype.equivFinOfCardEq (by simpa using size : Fintype.card U=K)).symm
  let f : Fin K ↪ Fin L := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨H,dim,clear⟩ := good f
  refine ⟨H,dim,fun c => ?_⟩
  obtain ⟨x,hx⟩ := clear (fun i => c (f i))
  refine ⟨x,fun h hh j hj => ?_⟩
  have z := hx h hh (e.symm ⟨j,inc hj⟩)
  simpa only [f,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Function.Embedding.coe_subtype,
    Equiv.apply_symm_apply] using z

theorem dictionary_size (n K : ℕ) (large : dimension_threshold K≤n) : K≤2^(n/4/K) := by
  by_cases z : K=0
  · simp [z]
  have sm : 4*(K*K)≤n := by
    have h : 1≤2*((K+1).log2+2) := by omega
    have q := Nat.mul_le_mul_right ((growing_scale K)^2) h
    have h₂ : 4*(K*K)≤(growing_scale K)^2 := by dsimp [growing_scale]; nlinarith [Nat.zero_le (K*K)]
    exact h₂.trans ((by simpa [dimension_threshold] using q : (growing_scale K)^2≤dimension_threshold K).trans large)
  have r : K≤n/4/K := (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith))
  exact r.trans (Nat.lt_two_pow_self (n:=n/4/K)).le

theorem dictionary_exists (K n : ℕ) (large : dimension_threshold K≤n) : ∃ b : Fin (2^(n/4/K)) → Frame n,
    all_selections K (uniform_hole (growing_scale K)) b := by
  classical
  let L := 2^(n/4/K)
  let P := all_selections (n:=n) (L:=L) K (uniform_hole (growing_scale K))
  have rate := many_bases n K large
  have nonempty : Nonempty (Fin L → Frame n) := ⟨fun _ => LinearEquiv.refl _ _⟩
  let all := Fintype.card (Fin L → Frame n)
  have pos : 0<all := Fintype.card_pos_iff.mpr nonempty
  have hn : 4≤n := by
    have q : 1024≤growing_scale K := by dsimp [growing_scale]; omega
    change 2*((K+1).log2+2)*(growing_scale K)^2≤n at large
    nlinarith [Nat.zero_le ((K+1).log2 * (growing_scale K)^2)]
  have factor : 2^1≤(2:ℕ)^(n/4) := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! no
  have eqn : (univ.filter fun b : Fin L → Frame n => ¬P b)=univ := by
    apply filter_true_of_mem; intro b _; exact no b
  change (univ.filter fun b : Fin L → Frame n => ¬P b).card*2^(n/4)≤all at rate
  rw [eqn,card_univ] at rate
  have h := Nat.mul_le_mul_left all factor
  change all*2^(n/4)≤all at rate
  omega

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.selected_flats
#print axioms Green53GrowingBasisCovers.dictionary_size
#print axioms Green53GrowingBasisCovers.dictionary_exists
