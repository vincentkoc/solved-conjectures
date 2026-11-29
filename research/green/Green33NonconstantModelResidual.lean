import Green33BoundedRationalResidual
import Green33IntegralPatternAlternative
import Green33NonsquareLeadingBudgets

/-! A nonconstant residual of the rational square-root model grows in
absolute value. It excludes integral sign patterns at every large index. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33CoreSpectrum Green33AbelianDefect Green33PolynomialBudgets
open scoped Classical Topology

theorem residual_grows (A:ℕ[X]) (F:ℚ[X])
    (rd:0<(A.map (Nat.castRingHom ℚ)-F^2).natDegree) :
    Tendsto (fun n:ℕ=>|((A.eval n:ℕ):ℝ)-((F.eval (n:ℚ):ℚ):ℝ)^2|) atTop atTop := by
  let ψ:=Nat.castRingHom ℚ
  let R:=A.map ψ-F^2
  have lim:=R.abs_tendsto_atTop (natDegree_pos_iff_degree_pos.mp rd)
  have nat:=lim.comp (tendsto_natCast_atTop_atTop (R:=ℚ))
  have real: Tendsto (fun n:ℕ=>((|R.eval (n:ℚ)|:ℚ):ℝ)) atTop atTop:=by
    apply tendsto_atTop.mpr;intro r
    obtain ⟨v,gt⟩:=exists_nat_gt r
    filter_upwards [nat.eventually_ge_atTop (v:ℚ)] with n hn
    exact gt.le.trans (by exact_mod_cast hn)
  convert real using 1
  funext n
  have val:(A.map ψ).eval (n:ℚ)=(A.eval n:ℕ):=by
    change (A.map ψ).eval (ψ n)=ψ (A.eval n);rw [eval_map_apply]
  simp [R,eval_sub,eval_pow,val]

theorem nonconstant_residual_density (A:ℕ[X]) (ad:0<A.natDegree) (H:ℕ) (F:ℚ[X]) (fd:0<F.natDegree)
    (model:Tendsto (fun n:ℕ=>(Real.sqrt (A.eval n:ℕ):ℂ)-((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0))
    (rd:0<(A.map (Nat.castRingHom ℚ)-F^2).natDegree) :
    zeroDensity (fun H n=>occurs H (A.eval n)) H := by
  have large:=eval_grows A ad
  apply (polynomial_divisor_criterion A ad H).mpr
  refine ⟨2,fun p _ pp odd=>?_⟩
  let pn:ℕ+:=⟨p,pp.pos⟩
  let K:=ZMod pn
  let half:=cyclic_half pn odd
  have non:1<Fintype.card K:=by dsimp only [K];rw [ZMod.card];exact pp.one_lt
  have oddK:Odd (Fintype.card K):=by dsimp only [K];rwa [ZMod.card]
  have each (S:Finset (Freq K)):Sparse (fun n=>compatible K half H (A.eval n) S):=by
    rcases integral_or_sparse half H S A.eval large F fd model with ⟨y,integer⟩|sparse
    · obtain ⟨C,bound⟩:=bounded_residual half oddK non H S A.eval large F model y integer
      apply sparse_of_eventually_not
      filter_upwards [bound,(residual_grows A F rd).eventually_gt_atTop C] with n test gt hit
      exact gt.not_ge (test hit)
    exact sparse
  obtain ⟨L,law⟩:=prime_masks pp odd H
  apply (sparse_union univ _ (fun S _=>each S)).eventually_mono (F:=fun n=>occursAt H p (A.eval n))
  filter_upwards [large.eventually_ge_atTop L] with n late hit
  obtain ⟨S,good⟩:=law (A.eval n) late hit
  exact ⟨S,mem_univ _,good⟩

#print axioms nonconstant_residual_density
end Green33PolynomialRigidity
