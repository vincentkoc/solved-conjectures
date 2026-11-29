import Green33EvenPolynomialModel
import Green33PrimeWitnessMasks
import Green33SquarefreePatternSieve
import Green33PolynomialPhaseWindows

/-! The squarefree part of a nonsquare leading coefficient cannot divide
any sufficiently large prime quotient. This rules out positive upper
Banach density for full abelian witnesses of such polynomial sizes. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33CoreSpectrum Green33PolynomialBudgets Green33AbelianDefect
open scoped Classical Topology

theorem eval_grows (A:ℕ[X]) (deg:0<A.natDegree):Tendsto A.eval atTop atTop:=by
  have non:A≠0:=by intro z;simp [z] at deg
  exact tendsto_atTop_mono (fun n=>(Nat.le_self_pow deg.ne' n).trans (power_le_eval A non n)) tendsto_id

theorem squarefree_model_density (A:ℕ[X]) (ad:0<A.natDegree) (H d:ℕ) (dp:0<d) (sf:Squarefree d)
    (dn:d≠1) (F:ℚ[X]) (fd:0<F.natDegree)
    (model:Tendsto (fun n:ℕ=>(Real.sqrt (A.eval n:ℕ):ℂ)-(Real.sqrt (d:ℝ):ℂ)*((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0)) :
    zeroDensity (fun H n=>occurs H (A.eval n)) H := by
  apply (polynomial_divisor_criterion A ad H).mpr
  refine ⟨d,fun p high pp odd=>?_⟩
  let pn:ℕ+:=⟨p,pp.pos⟩
  have non:1<Fintype.card (ZMod pn):=by rw [ZMod.card];exact pp.one_lt
  have miss:¬d∣Fintype.card (ZMod pn):=by
    rw [ZMod.card]
    intro dv
    rcases (Nat.dvd_prime pp).mp dv with e|e
    · exact dn e
    · omega
  have large:=eval_grows A ad
  have sparse:=squarefree_incompatible (cyclic_half pn odd) non H A.eval large F fd d dp sf miss model
  obtain ⟨L,law⟩:=prime_masks pp odd H
  apply sparse.eventually_mono (F:=fun n=>occursAt H p (A.eval n))
  filter_upwards [large.eventually_ge_atTop L] with n late hit
  exact law (A.eval n) late hit

theorem nonsquare_leading_density (A:ℕ[X]) (m H:ℕ) (mp:0 < m) (deg:A.natDegree=2*m)
    (ns:¬∃ b:ℕ,b^2=A.leadingCoeff) : zeroDensity (fun H n=>occurs H (A.eval n)) H := by
  obtain ⟨d,dp,sf,b,fac,F,fd,model⟩:=even_polynomial_model A m mp deg
  apply squarefree_model_density A (by omega) H d dp sf _ F (fd ▸ mp) model
  intro e;apply ns;exact ⟨b,by simpa [e] using fac⟩

#print axioms squarefree_model_density
#print axioms nonsquare_leading_density
end Green33PolynomialRigidity
