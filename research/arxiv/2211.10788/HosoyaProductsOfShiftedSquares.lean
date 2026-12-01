import CunninghamJonesSquareRootAtInfinity
import CunninghamJonesIntegralSquareGaps

/-! Large integer values of products of distinct shifted squares avoid squares. -/
namespace Arxiv.«2211.10788».MirroredSquareClasses
open Polynomial Finset Filter CunninghamChain.JonesQuadraticShifts
open scoped Classical
noncomputable section

def quadFactor {K : Type*} [CommRing K] (v : K) : K[X] := X^2+C v
def quadBank {K : Type*} [CommRing K] (v : ℕ → K) (A : Finset ℕ) : K[X] := ∏ a ∈ A,quadFactor (v a)

theorem quad_monic {K : Type*} [Field K] (v : K) : (quadFactor v).Monic :=
  monic_X_pow_add_C v (by decide : 2 ≠ 0)

theorem bank_not_polynomial_square {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {v : ℕ → K} {A : Finset ℕ} (ne : A.Nonempty) (nz : ∀ a ∈ A,v a ≠ 0)
    (distinct : Set.InjOn v (A:Set ℕ)) (q : K[X]) : quadBank v A ≠ q^2 := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(v a)) (by decide : 0 < 2)
  have zn : z≠0 := by intro h;rw [h] at hz;simp at hz;exact nz a ha hz
  have atz (b : ℕ) : (quadFactor (v b)).eval z = -v a + v b := by simp [quadFactor,hz]
  let g := quadBank v (A.erase a)
  have tail : g.eval z ≠ 0 := by
    rw [show g=quadBank v (A.erase a) from rfl,quadBank,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro b hb zero
    have eq : v b=v a := by rw [atz] at zero;linear_combination zero
    exact (ne_of_mem_erase hb) (distinct (mem_of_mem_erase hb) ha eq)
  have zero : (quadFactor (v a)).eval z=0 := by simp [atz]
  have factor : quadBank v A=quadFactor (v a)*g := (mul_prod_erase A _ ha).symm
  intro eq
  have vanish := congrArg (eval z) eq
  rw [factor,eval_mul,zero,zero_mul,eval_pow] at vanish
  have qz := (pow_eq_zero_iff (by decide : 2≠0)).mp vanish.symm
  have de := congrArg (fun f : K[X] => f.derivative.eval z) eq
  change (quadBank v A).derivative.eval z=(q^2).derivative.eval z at de
  rw [factor,derivative_mul,eval_add,eval_mul,eval_mul,zero,zero_mul,add_zero,derivative_pow] at de
  have der : (quadFactor (v a)).derivative.eval z=2*z := by simp [quadFactor,one_add_one_eq_two]
  simp only [der,eval_mul,qz,show 2-1=1 by decide,pow_one,mul_zero,zero_mul] at de
  exact (mul_ne_zero (mul_ne_zero (by norm_num) zn) tail) de

theorem nonsquare_bank_at_large_inputs {v : ℕ → ℤ} {A : Finset ℕ} (ne : A.Nonempty)
    (nz : ∀ a ∈ A,v a ≠ 0) (distinct : Set.InjOn v (A:Set ℕ)) :
    ∀ᶠ n : ℕ in atTop, ¬IsSquare (∏ a ∈ A, ((n:ℤ)^2+v a)) := by
  let f := quadBank (fun a => (v a:ℚ)) A
  have deg : f.natDegree=2*A.card := by
    rw [show f=quadBank (fun a => (v a:ℚ)) A from rfl,quadBank,
      natDegree_prod _ _ (fun a _ => (quad_monic _).ne_zero)]
    have each (a : ℕ) : (quadFactor (v a:ℚ)).natDegree=2 := by
      rw [quadFactor,natDegree_add_C,natDegree_X_pow]
    simp [each,mul_comm]
  have mon : f.Monic := monic_prod_of_monic _ _ (fun a _ => quad_monic _)
  have no (q : ℚ[X]) : f ≠ q^2 := by
    intro eq
    let j := algebraMap ℚ ℂ
    have mp := congrArg (Polynomial.map j) eq
    have diff : Set.InjOn (fun a => (v a:ℂ)) (A:Set ℕ) :=
      fun a ha b hb h => distinct ha hb (by change (v a:ℂ)=(v b:ℂ) at h;exact_mod_cast h)
    apply bank_not_polynomial_square ne (fun a ha => by exact_mod_cast nz a ha) diff (q.map j)
    simpa [f,quadBank,quadFactor,j,Polynomial.map_prod] using mp
  obtain ⟨q,dq,_,dr⟩ := polynomial_part (Finset.card_pos.mpr ne) (one_ne_zero (α:=ℚ)) deg (by simpa only [one_pow] using mon.leadingCoeff)
  filter_upwards [eventually_avoids_integer_squares (sub_ne_zero.mpr (no q)) (dr.trans_eq dq.symm)] with n cap
  rintro ⟨y,hy⟩
  apply cap y
  change (quadBank (fun a => (v a:ℚ)) A).eval (n:ℚ)=(y:ℚ)^2
  simp only [quadBank,eval_prod,quadFactor,eval_add,eval_pow,eval_X,eval_C]
  exact_mod_cast (show (∏ a ∈ A, ((n:ℤ)^2+v a))=y^2 by simpa only [pow_two] using hy)

#print axioms nonsquare_bank_at_large_inputs
end
end Arxiv.«2211.10788».MirroredSquareClasses
