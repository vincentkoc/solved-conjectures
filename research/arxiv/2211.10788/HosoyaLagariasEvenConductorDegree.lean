import HosoyaGoldenEvenRelativeDegree
import HosoyaGoldenPhaseDegree
import HosoyaReciprocalRadicalDegrees
import HosoyaLagariasEvenFields

/-! Moree and Stevenhagen's field F_(n,1) for every even positive n. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial IsCyclotomicExtension HosoyaRadicalClasses HosoyaEvenRadicals
noncomputable section

theorem lagarias_all_even_degrees {m : ℕ} (hm : 0 < m) :
    let n := 2*m
    let E := CyclotomicField n Golden
    let f := algebraMap Golden E
    let L := ((X^n-C (f lagariasRootQuotient))*(X^n-C (f lagariasInitialQuotient))).SplittingField
    Module.finrank E L*((if 4∣n then 2 else 1)*(if 11∣n then 2 else 1))=n^2 ∧
      Module.finrank ℚ L*((if 4∣n then 2 else 1)*(if 5∣n then 2 else 1)*(if 11∣n then 2 else 1))=
        2*n.totient*n^2 := by
  let n := 2*m
  let E := CyclotomicField n Golden
  let f := algebraMap Golden E
  let L := ((X^n-C (f lagariasRootQuotient))*(X^n-C (f lagariasInitialQuotient))).SplittingField
  have hn : 0 < n := by dsimp [n];omega
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n:Golden) := ⟨by exact_mod_cast hn.ne'⟩
  let : IsCyclotomicExtension {n} Golden E := CyclotomicField.isCyclotomicExtension n Golden
  let : FiniteDimensional Golden E := IsCyclotomicExtension.finiteDimensional {n} Golden E
  let : FiniteDimensional ℚ E := Module.Finite.trans Golden E
  obtain ⟨z,pz⟩ := exists_isPrimitiveRoot Golden E (Set.mem_singleton n) hn.ne'
  obtain ⟨w,wa,wb,_,_⟩ := place_eleven
  have na : A≠0 := fun h => wa (by rw [h,map_zero])
  have nb : B≠0 := fun h => wb (by rw [h,map_zero])
  have same : Module.finrank E L=Module.finrank E (pairPolynomial E n).SplittingField := by
    let degree := fun x y : E => Module.finrank E ((X^n-C x)*(X^n-C y)).SplittingField
    change degree (f lagariasRootQuotient) (f lagariasInitialQuotient)=degree (f A) (f B)
    rw [quotient_coordinates.1,quotient_coordinates.2,map_inv₀ f A,map_inv₀ f (A*B),map_mul f]
    exact reciprocal_degree hn pz ((_root_.map_ne_zero f).mpr na) ((_root_.map_ne_zero f).mpr nb)
  let c := (if 4∣n then 2 else 1)*(if 11∣n then 2 else 1)
  have rel : Module.finrank E L*c=n^2 := by rw [same];exact golden_even_relative_degree hm
  have phase := golden_phase_degree hn
  change Module.finrank ℚ E=(if 5∣n then 1 else 2)*n.totient at phase
  refine ⟨rel,?_⟩
  change Module.finrank ℚ L*((if 4∣n then 2 else 1)*(if 5∣n then 2 else 1)*(if 11∣n then 2 else 1))=2*n.totient*n^2
  rw [←Module.finrank_mul_finrank ℚ E L,phase]
  change Module.finrank E L*((if 4∣n then 2 else 1)*(if 11∣n then 2 else 1))=n^2 at rel
  by_cases h : 5∣n <;> simp only [h,if_true,if_false,one_mul,mul_one] <;>
    nlinarith only [congrArg (fun s => 2*n.totient*s) rel]

#print axioms lagarias_all_even_degrees
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
