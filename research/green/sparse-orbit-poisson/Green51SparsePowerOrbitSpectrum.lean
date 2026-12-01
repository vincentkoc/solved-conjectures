import Green51FullPowerTraceMean
import Green51BinaryPowerOrbitFibres

/-! # Fourier coefficients of the uniform power image -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerOrbitOptima
open scoped Classical

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def spectrum (D : Finset K) (c : K) : ℤ := ∑ x∈D,additive (x*c)

theorem weighted_power (j : ℕ) (pj : 0 < j) (g : K → ℤ) :
    (∑ x : Kˣ,g ((x:K)^j))=(j.gcd (Fintype.card K-1):ℤ)*(∑ y∈orbit K j,g y) := by
  let f := fun x : Kˣ => (x:K)^j
  have maps (x : Kˣ) (_ : x∈(univ : Finset Kˣ)) : f x∈orbit K j :=
    mem_image.mpr ⟨x,mem_univ _,rfl⟩
  rw [←sum_fiberwise_of_maps_to maps (fun x : Kˣ => g (f x)),mul_sum]
  apply sum_congr rfl
  intro y hy
  calc
    _ = ∑ x∈univ.filter (fun x : Kˣ => f x=y),g y := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,orbit_fibres K pj hy]

theorem orbit_fourier {j : ℕ} (pj : 0 < j) (c : K) (nz : c≠0) :
    |(spectrum (orbit K j) c:ℝ)| ≤ Real.sqrt (Fintype.card K) := by
  let d := j.gcd (Fintype.card K-1)
  have pos : 0 < (d:ℝ) := by exact_mod_cast (Nat.gcd_pos_of_pos_left _ pj)
  have eq : (transform (fun x : Kˣ => (x:K)^j) c:ℤ)=d*spectrum (orbit K j) c :=
    weighted_power j pj (fun v => additive (v*c))
  have h := real_bound pj c nz
  rw [eq,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos pos] at h
  exact le_of_mul_le_mul_left h pos

theorem spectrum_energy (D : Finset K) :
    (∑ c : K,spectrum D c^2)=(D.card:ℤ)*Fintype.card K := by
  have tr (c : K) : transform (fun x : D => (x:K)) c=spectrum D c := by
    exact Finset.sum_attach D (fun x => additive (x*c))
  have f (x : D) : (univ.filter (fun y : D => (y:K)=x.val))={x} := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_singleton,Subtype.ext_iff]
  have en := parseval (fun x : D => (x:K))
  simpa only [tr,f,card_singleton,Int.cast_one,Nat.cast_one,one_mul,sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul] using en

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.spectrum
#print axioms Green51SparseOrbitCounts.weighted_power
#print axioms Green51SparseOrbitCounts.orbit_fourier
#print axioms Green51SparseOrbitCounts.spectrum_energy
