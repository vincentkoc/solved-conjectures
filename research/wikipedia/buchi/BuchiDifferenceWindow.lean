import BuchiConicWeightedMoment

/-! Fourier inversion for a translated difference window, with its exact nonnegative spectral mass. -/

set_option pp.fullNames true

open Finset Complex
open scoped ComplexConjugate
open Arxiv.«2501.03234».ThetaFourier (amp orthog)
open Arxiv.«2501.03234».ThetaInverseGraphFourthMoment (conjugate)
namespace Buchi.ConicWindow

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Fintype U]

noncomputable def mult (f : U → ZMod p) (z : ZMod p) : ℕ := (univ.filter (fun u => f u=z)).card

noncomputable def spectrum (f : U → ZMod p) (k : ZMod p) : ℂ :=
  ∑ u, ZMod.stdAddChar (f u * k)

noncomputable def incidence (f : U → ZMod p) (I : Finset (ZMod p)) (t : ZMod p) : ℕ :=
  ∑ i ∈ I, ∑ j ∈ I, mult f (t+i-j)

theorem invert_mult (f : U → ZMod p) (z : ZMod p) :
    (p : ℂ) * mult f z = ∑ k : ZMod p, ZMod.stdAddChar (-z*k) * spectrum f k := by
  simp only [spectrum,mul_sum,←AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [←add_mul,orthog,neg_add_eq_zero]
  rw [←sum_filter]
  simp [mult,mul_comm,eq_comm]

theorem window_transform (I : Finset (ZMod p)) (t k : ZMod p) :
    ∑ i ∈ I, ∑ j ∈ I, ZMod.stdAddChar (-(t+i-j)*k) =
    ZMod.stdAddChar (-t*k) * (‖amp I k‖^2 : ℝ) := by
  rw [←normSq_eq_norm_sq,←Complex.mul_conj]
  simp only [amp,map_sum,conjugate,mul_sum,sum_mul,←AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

theorem window_expansion (f : U → ZMod p) (I : Finset (ZMod p)) (t : ZMod p) :
    (p : ℂ) * incidence f I t =
      ∑ k : ZMod p, ZMod.stdAddChar (-t*k) * (‖amp I k‖^2 : ℝ) * spectrum f k := by
  simp only [incidence,Nat.cast_sum,mul_sum,invert_mult]
  calc
    _ = ∑ i ∈ I, ∑ k : ZMod p, ∑ j ∈ I, ZMod.stdAddChar (-(t+i-j)*k) * spectrum f k := by
      apply sum_congr rfl;intro i _;rw [sum_comm]
    _ = _ := by rw [sum_comm];simp_rw [←sum_mul,window_transform]

theorem window_mass (I : Finset (ZMod p)) : ∑ k : ZMod p, ‖amp I k‖^2 = (p:ℝ)*I.card := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [←show ∀ k : ZMod p, ZMod.stdAddChar (-(0:ZMod p)*k) * ((‖amp I k‖^2:ℝ):ℂ) =
    ((‖amp I k‖:ℝ):ℂ)^2 by simp]
  simp_rw [←window_transform I 0]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ k : ZMod p, ZMod.stdAddChar (-(0+i-j)*k) := by
      apply sum_congr rfl;intro i _;rw [sum_comm]
    _ = _ := by simp only [orthog]; simp [sub_eq_zero,Finset.sum_ite_eq,mul_comm]

theorem window_bound (I : Finset (ZMod p)) (k : ZMod p) : ‖amp I k‖ ≤ I.card := by
  unfold amp
  exact (norm_sum_le _ _).trans_eq (by simp [show ∀ x : ZMod p, ‖ZMod.stdAddChar x‖ = 1 from fun _ => Circle.norm_coe _])

#print axioms Buchi.ConicWindow.invert_mult
#print axioms Buchi.ConicWindow.window_transform
#print axioms Buchi.ConicWindow.window_expansion
#print axioms Buchi.ConicWindow.window_mass
#print axioms Buchi.ConicWindow.window_bound

end Buchi.ConicWindow
