import ThetaPrimitiveMomentLower
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Möbius inversion over conductors, with a test on characters at a fixed ambient modulus. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveConductorTrace
open Finset DirichletCharacter ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
variable {q : ℕ} [NeZero q]
local notation "Char" => DirichletCharacter ℂ

def exactSum (F : Char q → ℂ) (d : ℕ) := ∑ χ : Char q,if χ.conductor=d then F χ else 0
def below (F : Char q → ℂ) (d : ℕ) := ∑ χ : Char q,if χ.conductor∣d then F χ else 0

theorem partition (F : Char q → ℂ) {n : ℕ} (hn : 0<n) :
    ∑ d∈n.divisors,exactSum F d=below F n := by
  classical
  unfold exactSum below
  rw [sum_comm]
  apply sum_congr rfl;intro χ _
  simp [Nat.mem_divisors,hn.ne']

theorem inversion (F : Char q → ℂ) : exactSum F q=
    ∑ x∈q.divisorsAntidiagonal,(μ x.1:ℂ)*below F x.2 :=
  (sum_eq_iff_sum_mul_moebius_eq.mp (fun _ hn => partition F hn) q (NeZero.pos q)).symm

theorem lifts (F : Char q → ℂ) {d : ℕ} (hd : d∣q) :
    below F d=∑ ψ : Char d,F (changeLevel hd ψ) := by
  classical
  have he : univ.filter (fun χ : Char q => χ.conductor∣d)=univ.image (changeLevel (R:=ℂ) hd) := by
    ext χ
    simp only [mem_filter,mem_univ,true_and,mem_image,exists_true_left]
    constructor
    · intro h
      exact ⟨changeLevel h χ.primitiveCharacter,by rw [←changeLevel_trans,changeLevel_primitiveCharacter]⟩
    · rintro ⟨ψ,rfl⟩
      simpa only [conductor_changeLevel] using ψ.conductor_dvd_level
  unfold below;rw [←sum_filter,he,sum_image (changeLevel_injective hd).injOn]

theorem unit_below {d : ℕ} (hd : d∣q) {a : ℤ} (ha : IsCoprime a (q:ℤ)) :
    below (fun χ : Char q => χ (a:ZMod q)) d =
      if (a:ZMod d)=1 then (d.totient:ℂ) else 0 := by
  haveI : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
  rw [lifts _ hd]
  simpa only [changeLevel_eq_cast_of_dvd' _ hd ha] using (sum_characters_eq ℂ (a:ZMod d))

theorem unit_trace {a : ℤ} (ha : IsCoprime a (q:ℤ)) :
    exactSum (fun χ : Char q => χ (a:ZMod q)) q =
      ∑ x∈q.divisorsAntidiagonal,(μ x.1:ℂ)*(if (a:ZMod x.2)=1 then (x.2.totient:ℂ) else 0) := by
  rw [inversion];apply sum_congr rfl;intro x hx
  rw [unit_below (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)) ha]

#print axioms partition
#print axioms inversion
#print axioms unit_trace
end
end Arxiv.«2501.03234».ThetaPrimitiveConductorTrace
