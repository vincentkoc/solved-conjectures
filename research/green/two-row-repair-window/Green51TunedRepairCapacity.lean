import Green51FiniteAdaptiveCapacity
import Green51HorizontalDensityScale
import Green51RepairWindowTailEstimates

/-! # Capacity for an adaptive correction below the tuned row count -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51RandomCubicWindow Green51AdaptiveShearRepair Green51SparseCoverTime Green51BalancedOmissions
open scoped Classical

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem two_earlier (m e : ℕ) {n : ℕ} (len : 2 ≤ n) :
    loadAt K m e (n-2)=4*loadAt K m e n := by
  have step : (2:ℝ)^n=(2:ℝ)^(n-2)*4 := by
    conv_lhs => rw [show n=n-2+2 by omega,pow_add]
    norm_num
  simp only [loadAt,rate,step]
  ring

theorem index_cap {m : ℕ} (big : 256 ≤ m) (dim : Fintype.card K=2^m) (e : ℕ) :
    let d := 2^(e+m)-3
    (Fintype.card K:ℝ)/(orbit K d).card ≤ 2*Real.exp (-Real.log (orbitError K d)) := by
  let d := 2^(e+m)-3
  let h : ℝ := (orbit K d).card
  let q : ℝ := Fintype.card K
  let ε := orbitError K d
  have hp : 0<h := by unfold h;exact_mod_cast card_pos.mpr (orbit_nonempty (K:=K) d)
  have qp : 0<q := by unfold q;exact_mod_cast Fintype.card_pos
  have ep : 0<ε := (orbit_error_size (K:=K) d).1
  have scale := orbit_error_dominated big dim e
  change ε≤2*h/q at scale
  change q/h≤2*Real.exp (-Real.log ε)
  rw [Real.exp_neg,Real.exp_log ep,←div_eq_mul_inv,div_le_div_iff₀ hp ep]
  linarith [(le_div_iff₀ qp).mp scale,mul_comm ε q]

theorem tuned_capacity_bound {m n : ℕ} (big : 256 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (z : (Fin n → Kˣ×K) → Fin n → K) :
    let d := 2^(e+m)-3
    let v := -Real.log (orbitError K d)
    let μ := loadAt K m e n
    0<v → (7/4)*v≤μ → μ≤(7/2)*v → event_mean (fun u => shatters m e (z u) u) ≤
      (n:ℝ)/Fintype.card K + (160/v+(2+28*v)*Real.exp (-v/15)) := by
  let d := 2^(e+m)-3
  let v := -Real.log (orbitError K d)
  let μ := loadAt K m e n
  let q : ℝ := Fintype.card K
  let h : ℝ := (orbit K d).card
  let k := ⌊(8/5)*v⌋₊
  have hp : 0<h := by unfold h;exact_mod_cast card_pos.mpr (orbit_nonempty (K:=K) d)
  have size : ((cells K d).card:ℝ)*rate n=μ := by
    simp only [cells,card_product,card_univ,Nat.cast_mul,μ,loadAt,d]
    ring
  have cross : (q/h)*μ=q^2*rate n := by
    change q/h*(q*h*rate n)=_
    field_simp
    <;> ring
  change 0<v → (7/4)*v≤μ → μ≤(7/2)*v → _
  intro pos lo hi
  obtain ⟨gap,tail⟩ := bad_cutoff_bound pos lo hi (index_cap big dim e)
  change μ/(μ-k)^2+(1+2*(q/h)*μ)/(2:ℝ)^k ≤ _ at tail
  rw [mul_assoc 2,cross] at tail
  have orig := finite_capacity_bound (by omega : 2 ≤ m) dim e k z (by
    change (k:ℝ)<((cells K d).card:ℝ)*rate n
    rw [size]
    exact gap)
  change _ ≤ ((cells K d).card*rate n)/(((cells K d).card:ℝ)*rate n-k)^2 +
    ((n:ℝ)/q+(1+2*q^2*rate n)/(2:ℝ)^k) at orig
  rw [size] at orig
  rw [←mul_assoc 2 (q^2) (rate n)] at tail
  change _≤(n:ℝ)/q+(160/v+(2+28*v)*Real.exp (-v/15))
  linarith

end Green51RepairCapacity

#print axioms Green51RepairCapacity.two_earlier
#print axioms Green51RepairCapacity.index_cap
#print axioms Green51RepairCapacity.tuned_capacity_bound
