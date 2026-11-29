import Green51CriticalSparseScale
import Green51SparseConditionalEntropy
import Green51UniformHyperplaneWindow

/-! # Conditional scarcity exponent at the actual fixed-size Poisson window -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Green51PoissonRows Green51HyperplaneAsymptotic Green51OneHoleRoots Green51BoundaryPairs Real Filter
open scoped Classical Topology Pointwise

theorem critical_root_orbits (d : ℕ→ℕ) {t : ℝ}
    (center : Tendsto (fun n => ((4*d n:ℕ):ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.log (((irregularRows (Half n) (4*d n)).card:ℝ)/(uniqueRows (Half n) (4*d n)).card)/
      (4*(d n:ℝ)*Real.log (volume n))) atTop (𝓝 (-(3/8:ℝ))) := by
  have v (n : ℕ) : (volume n:ℝ)=8*(2^n:ℕ) := by exact_mod_cast (half_size n)
  have cc : Tendsto (fun n => (d n:ℝ)^2/(2^n:ℕ)-Real.log (8*(2^n:ℕ):ℝ)) atTop (𝓝 t) := by
    apply center.congr
    intro n
    rw [v,Nat.cast_mul,Nat.cast_ofNat]
    ring
  obtain ⟨above,sparse,ratio⟩ := critical_sparse_scale d cc
  have product := (conditional_entropy above sparse).mul ratio
  norm_num at product
  apply product.congr'
  have logs := (sparse_input_rates above sparse).2.1.eventually_gt_atTop 0
  filter_upwards [logs] with n l
  rw [v n]
  push_cast
  field_simp <;> ring

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.critical_root_orbits
