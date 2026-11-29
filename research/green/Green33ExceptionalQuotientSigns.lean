import Green33PolynomialSignCongruence
import Green33IntegralPatternAlternative

/-! Outside a set of zero upper Banach density, simultaneous quotient
observations place the whole quotient order in one of two integer factors. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33CoreSpectrum
open scoped Classical Topology
variable (K:Type*) [AddCommGroup K] [Fintype K] [DecidableEq K]

def signHit (N k:ℕ) (d v:ℤ):Prop:=(N:ℤ)∣d*(2*k+1)-2*v ∨ (N:ℤ)∣d*(2*k+1)+2*v

theorem exceptional_quotient_signs (half:∀ z:K,∃ u,u+u=z) (odd:Odd (Fintype.card K)) (non:1<Fintype.card K)
    (H:ℕ) (k:ℕ→ℕ) (large:Tendsto k atTop atTop) (F:ℚ[X]) (fd:0<F.natDegree)
    (model:Tendsto (fun n:ℕ=>(Real.sqrt (k n):ℂ)-((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0))
    (d:ℤ) (P:ℤ[X]) (grid:∀ n:ℕ,((P.eval (n:ℤ):ℤ):ℚ)=(d:ℚ)*F.eval (n:ℚ)) :
    let N:=Fintype.card K
    Sparse (fun n=>(∃ S,compatible K half H (k n) S) ∧ IsUnit ((d:ZMod N)*(2*(k n:ZMod N)+1)) ∧
      ¬signHit N (k n) d (P.eval (n:ℤ))) := by
  let N:=Fintype.card K
  let bad (n:ℕ):Prop:=IsUnit ((d:ZMod N)*(2*(k n:ZMod N)+1)) ∧ ¬signHit N (k n) d (P.eval (n:ℤ))
  let E (S:Finset (Freq K)) (n:ℕ):Prop:=compatible K half H (k n) S ∧ bad n
  have each (S:Finset (Freq K)):Sparse (E S):=by
    rcases integral_or_sparse half H S k large F fd model with ⟨y,integer⟩|rare
    · apply sparse_of_eventually_not
      filter_upwards [integral_model_sign half odd non H S k large F model y integer d P grid] with n law hit
      obtain ⟨obs,unit,wrong⟩:=hit
      apply wrong
      rcases law obs unit with pos|neg
      · left;apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,Int.cast_one]
        exact sub_eq_zero.mpr pos
      · right;apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,Int.cast_one]
        linear_combination neg
    exact rare.eventually_mono (.of_forall fun _ hit=>hit.1)
  apply (sparse_union univ E (fun S _=>each S)).eventually_mono
  exact .of_forall (fun n ⟨⟨S,obs⟩,wrong⟩=>⟨S,mem_univ _,obs,wrong⟩)

#print axioms exceptional_quotient_signs
end Green33PolynomialRigidity
