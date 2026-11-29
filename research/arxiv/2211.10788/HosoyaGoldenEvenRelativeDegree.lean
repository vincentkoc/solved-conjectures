import HosoyaEvenConductorSquares
import HosoyaGoldenPhaseEmbedding
import HosoyaAllEvenDegreeFormula

/-! All conductors for the even radical field over the golden cyclotomic phase. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial IsCyclotomicExtension HosoyaRadicalClasses
noncomputable section

theorem golden_even_relative_degree {m : ℕ} (hm : 0<m) :
    let n := 2*m
    let E := CyclotomicField n Golden
    Module.finrank E (pairPolynomial E n).SplittingField *
      ((if 4∣n then 2 else 1)*(if 11∣n then 2 else 1)) = n^2 := by
  let n := 2*m
  let E := CyclotomicField n Golden
  let D := CyclotomicField (5*n) ℚ
  have hn : 0<n := by dsimp [n];omega
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n:Golden) := ⟨by exact_mod_cast hn.ne'⟩
  let : NeZero (5*n) := ⟨by positivity⟩
  let : IsCyclotomicExtension {n} Golden E := CyclotomicField.isCyclotomicExtension n Golden
  let : IsCyclotomicExtension {5*n} ℚ D := CyclotomicField.isCyclotomicExtension (5*n) ℚ
  let : FiniteDimensional Golden E := IsCyclotomicExtension.finiteDimensional {n} Golden E
  let : FiniteDimensional ℚ E := Module.Finite.trans Golden E
  let : IsAbelianGalois ℚ D := IsCyclotomicExtension.isAbelianGalois {5*n} ℚ D
  obtain ⟨f⟩ := phase_embedding hn
  let : IsAbelianGalois ℚ E := IsAbelianGalois.of_algHom f
  obtain ⟨z,p⟩ := exists_isPrimitiveRoot Golden E (Set.mem_singleton n) hn.ne'
  have bound := even_degree_times_squares hm p
  have cnt := conductor_square_count hn (show Even n from ⟨m,by dsimp [n];omega⟩) f.toRingHom p
  change Module.finrank E (pairPolynomial E n).SplittingField * _ = _
  rwa [cnt] at bound

#print axioms golden_even_relative_degree
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
