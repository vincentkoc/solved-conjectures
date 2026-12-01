import CunninghamJonesTameRootDistances

/-! An approximate odd root of two at its natural radius generates
a field containing a genuine root of the same binomial. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField
open scoped Classical
noncomputable section

theorem nearby_radical {e : ℕ} (ep : 0<e) {z : Dyadic}
    (size : ‖z‖^e=‖(2:Dyadic)‖) (close : ‖z^e-2‖<‖(2:Dyadic)‖) :
    ∃ u : Dyadic,u^e=2 ∧ ‖u-z‖<‖z‖ := by
  let T : Dyadic[X] := X^e-C 2
  have tm : T.Monic := monic_X_pow_sub_C _ ep.ne'
  have td : T.natDegree=e := natDegree_X_pow_sub_C
  have root (u : Dyadic) (hu : u∈T.roots) : u^e=2 := by
    have h := (mem_roots tm.ne_zero).mp hu
    simpa [IsRoot,T,sub_eq_zero] using h
  by_contra! none
  have lower (S : Multiset Dyadic) (h : ∀ y∈S,‖z‖≤‖z-y‖) :
      ‖z‖^S.card≤‖(S.map (z-·)).prod‖ := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons y S ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
      exact mul_le_mul (h _ (Multiset.mem_cons_self ..)) (ih fun v hv => h _ (Multiset.mem_cons_of_mem hv)) (by positivity) (norm_nonneg _)
  have b := lower T.roots (fun y hy => (norm_sub_rev z y) ▸ none y (root y hy))
  rw [←(IsAlgClosed.splits T).eval_eq_prod_roots_of_monic tm _,←(IsAlgClosed.splits T).natDegree_eq_card_roots,td,size] at b
  exact (not_le.mpr close) (by simpa [T] using b)

theorem radical_in_adjoin {e : ℕ} (odd : Odd e) {z : Dyadic}
    (size : ‖z‖^e=‖(2:Dyadic)‖) (close : ‖z^e-2‖<‖(2:Dyadic)‖) :
    ∃ u : Dyadic,u^e=2 ∧ u∈ℚ_[2]⟮z⟯ := by
  obtain ⟨u,pow,near⟩ := nearby_radical odd.pos size close
  have nz : u≠0 := by intro zero;simp [zero,zero_pow odd.pos.ne'] at pow
  have eq : ‖z‖=‖u‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) odd.pos.ne').mp
    (size.trans (by rw [←pow,norm_pow]))
  refine ⟨u,pow,IsKrasner.krasner (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) u)).separable
    (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral _) ?_⟩
  intro v conj ne
  obtain ⟨σ,hσ⟩ := isConjRoot_iff_exists_algEquiv.mp conj
  have vp : v^e=2 := σ.injective (by rw [map_pow,hσ,pow,map_ofNat])
  rw [eq] at near
  exact near.trans_le ((norm_sub_rev v u) ▸ separated odd nz (vp.trans pow.symm) ne.symm)

#print axioms nearby_radical
#print axioms radical_in_adjoin
end
end CunninghamChain.JonesFactorCounting.TameFields
