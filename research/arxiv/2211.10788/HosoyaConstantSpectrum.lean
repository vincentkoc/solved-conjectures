import HosoyaPositiveSpectra
import HosoyaSpectralGeometric
import HosoyaGeometricDivisors

/-! A positive-frequency integer factor of an upper Hosoya progression is constant on one side. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial HosoyaRadicalClasses
noncomputable section

private theorem upper_positive (r : ℕ) : 0 < lucasFibonacciSum r := by
  have h := Nat.fib_pos.mpr (by omega : 0<r+2)
  unfold lucasFibonacciSum
  omega

private theorem constant_of_positive_geometric {K : Type*} [Field K] [CharZero K]
    (ι : K →+* ℝ) {q : K} {r d : ℕ} {f g : ℕ → ℤ} (positive : 0 < ι q)
    (geom : ∀ n : ℕ, (f n:K)=(f 0:K)*q^n)
    (prod : ∀ n, f n*g n=(lucasFibonacciSum (r+d*n):ℤ)) :
    ∀ n, f n=f 0 := by
  have nonzero : f 0 ≠ 0 := by
    intro z
    have h := prod 0
    simp [z] at h
    exact (upper_positive r).ne' (by exact_mod_cast h.symm)
  obtain ⟨ε,sg,form⟩ := signed_geometric_divisor geom prod
  rcases sg with rfl|rfl
  · simpa using form
  · have h := geom 1
    rw [form 1,pow_one,pow_one,Int.cast_mul,Int.cast_neg,Int.cast_one] at h
    have z : (-1:K) = q := mul_left_cancel₀ (by exact_mod_cast nonzero : (f 0:K)≠0) h
    rw [←z,map_neg,map_one] at positive
    linarith

theorem positive_hosoya_factor (ι : Golden →+* ℝ) (r d : ℕ) (hd : 0<d)
    (F G : FrequencyAlgebra Golden) (f g : ℕ → ℤ)
    (pf : ∀ a ∈ F.coeff.support, 0<ι a) (pg : ∀ a ∈ G.coeff.support, 0<ι a)
    (hf : ∀ n : ℕ, momentHom n F=(f n:Golden)) (hg : ∀ n : ℕ, momentHom n G=(g n:Golden))
    (prod : ∀ n, f n*g n=(lucasFibonacciSum (r+(2*d)*n):ℤ)) :
    (∀ n, f n=f 0) ∨ (∀ n, g n=g 0) := by
  have ds : 0<2*d := by omega
  obtain ⟨u0,neq,a0⟩ := distinct_progression r (2*d) ds
  obtain ⟨v0,b0⟩ := other_progression_nonzero r (2*d)
  have positive_pow {x : Golden} (nz : x^(2*d)≠0) : 0<ι (x^(2*d)) := by
    have ne : ι (x^d)≠0 := fun e => nz (by rw [mul_comm 2 d,pow_mul,
      (map_eq_zero ι).mp e,zero_pow (by decide : 2≠0)])
    rw [mul_comm 2 d,pow_mul,map_pow]
    exact sq_pos_of_ne_zero ne
  have freq := frequency_product_of_moments F G u0 v0
    (fun a ha z => (pf a ha).ne' (by rw [z,map_zero]))
    (fun a ha z => (pg a ha).ne' (by rw [z,map_zero])) (A:=plusAmp r) (B:=minusAmp r)
    (fun n => by rw [hf,hg,←binet_progression]; exact_mod_cast prod n)
  have amp : plusAmp r+minusAmp r ≠ 0 := by
    rw [←binet_pair]
    exact_mod_cast (upper_positive r).ne'
  rcases singleton_spectrum ι F G (positive_pow u0) (positive_pow v0) neq a0 b0
    pf pg (irreducible_amplitude_binomials r) freq with left|right
  · left
    obtain ⟨q,hq,geom⟩ := geometric_of_singleton_spectrum F G amp freq left
    exact constant_of_positive_geometric ι (pf _ hq) (by simpa only [hf] using geom) prod
  · right
    obtain ⟨q,hq,geom⟩ := geometric_of_singleton_spectrum G F amp ((mul_comm G F).trans freq) right
    exact constant_of_positive_geometric ι (pg _ hq) (by simpa only [hg] using geom)
      (fun n => (mul_comm _ _).trans (prod n))

#print axioms positive_hosoya_factor
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
