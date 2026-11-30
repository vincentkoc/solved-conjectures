import Erdos722ResilientOrbitLabellings
import Erdos722UniformRegularPackingLimit

/-! Uniform sparse-obstacle threshold on the regular point set. Double
counting the invariant obstacle degrees saves a full power of the order. -/
namespace Erdos722.ResilientOrbits
open Finset Equiv Filter Topology CyclicPacking HigherRegularPacking
open scoped Classical
noncomputable section

theorem image_charge_bound {G : Type*} [Group G] [Fintype G] (D F : Finset (Finset G))
    {r k v : ℕ} (order : Fintype.card G=v) (rank : 1≤r) (rk : r≤k)
    (u : ∀ A∈D,A.card=k) (f : ∀ B∈F,B.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (stable : invariantUnderRight F)
    {c q : ℝ} (hq : 0<q) (pos : 0<v)
    (choose : q*(v:ℝ)^k≤v.choose k) (sparse : (F.card:ℝ)≤c*(v:ℝ)^(k-r+1)) :
    (2*k*v^(r-1)*F.card+D.card*(2*k*degreeAt F 1):ℕ)*(2/(v.choose k:ℝ))
      ≤ 4*k*(1+k)*c/q := by
  have cnt := (partial_degrees rk rank u thin).1
  rw [order] at cnt
  have reg := regular_degree f stable (1:G)
  rw [order] at reg
  have pow : v^r=v^(r-1)*v := by conv_lhs => rw [show r=r-1+1 by omega,pow_succ]
  have term : D.card*(2*k*degreeAt F 1)≤2*k*v^(r-1)*(F.card*k) := by
    calc
      _≤v^r*(2*k*degreeAt F 1) := Nat.mul_le_mul_right _ cnt
      _=2*k*v^(r-1)*(v*degreeAt F 1) := by rw [pow];ring
      _=_ := by rw [reg]
  have raw : 2*k*v^(r-1)*F.card+D.card*(2*k*degreeAt F 1)≤2*k*(1+k)*v^(r-1)*F.card := by
    calc
      _≤2*k*v^(r-1)*F.card+2*k*v^(r-1)*(F.card*k) := Nat.add_le_add_left term _
      _=_ := by ring
  have bound : ((2*k*v^(r-1)*F.card+D.card*(2*k*degreeAt F 1):ℕ):ℝ)≤2*k*(1+k)*c*(v:ℝ)^k := by
    calc
      _≤((2*k*(1+k)*v^(r-1)*F.card:ℕ):ℝ) := by exact_mod_cast raw
      _≤(2*k*(1+k)*(v:ℝ)^(r-1))*(c*(v:ℝ)^(k-r+1)) := by
        push_cast
        exact mul_le_mul_of_nonneg_left sparse (by positivity)
      _=2*k*(1+k)*c*((v:ℝ)^(r-1)*(v:ℝ)^(k-r+1)) := by ring
      _=_ := by rw [←pow_add,show r-1+(k-r+1)=k by omega]
  have vp : 0<(v:ℝ)^k := pow_pos (by exact_mod_cast pos) _
  have den : 0<(v.choose k:ℝ) := lt_of_lt_of_le (mul_pos hq vp) choose
  have cn : 0≤c := by
    by_contra! neg
    exact ((mul_neg_of_neg_of_pos neg (pow_pos (by exact_mod_cast pos) _)).not_ge
      ((Nat.cast_nonneg _).trans sparse))
  rw [←mul_div_assoc,div_le_iff₀ den]
  calc
    _≤(2*k*(1+k)*c*(v:ℝ)^k)*2 := mul_le_mul_of_nonneg_right bound (by norm_num)
    _=(4*k*(1+k)*c/q)*(q*(v:ℝ)^k) := by field_simp;ring
    _≤_ := mul_le_mul_of_nonneg_left choose (by positivity)

theorem eventually_resilient {r k : ℕ} (rank : 2≤r) (large : 2*r<k) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
      ∀ D F : Finset (Finset G),(∀ A∈D,A.card=k) → (∀ B∈F,B.card=k) →
      (∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) → invariantUnderRight F →
      (F.card:ℝ)≤c*(v:ℝ)^(k-r+1) →
      ∃ σ : Perm G,(∀ A∈D,A.map σ.toEmbedding∉F) ∧
        ∀ g : G,g≠1 → ∀ A∈D,∀ B∈D,¬translateMatch A B (Equiv.mulRight g) σ := by
  let b := boundaryCost r k
  have hb : b<1 := boundary_cost_lt_one rank
  let η : ℝ := min (1/2) ((1-b)/2)
  have hp : 0<η := lt_min (by norm_num) (by linarith)
  have hh : η≤1/2 := min_le_left ..
  have gap : b<1-η := by have h : η≤(1-b)/2 := min_le_right ..;linarith
  let q : ℝ := (1/(k.factorial:ℝ))/2
  have hq : 0<q := by dsimp [q];positivity
  have diff : q<1/(k.factorial:ℝ) := by dsimp [q] at *;linarith
  have hv := (normalized_shifted_choose 0 k).eventually_const_lt diff
  have hf := (failure_envelope_limit rank large).eventually_lt_const gap
  have pk : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  let c := η*q/(4*k*(1+k))
  refine ⟨c,by dsimp [c];positivity,?_⟩
  filter_upwards [hv,hf,eventually_ge_atTop (2*k+1)] with v bv bv' sz
  intro G _ _ order D F u f thin stable sparse
  have pos : 0<v := by omega
  have vp : 0<(v:ℝ)^k := pow_pos (by exact_mod_cast pos) _
  have choose : q*(v:ℝ)^k≤v.choose k := by
    apply (le_div_iff₀ vp).mp
    simpa using bv.le
  have budget := image_charge_bound D F order (by omega : 1≤r) (by omega : r≤k) u f thin stable hq pos choose sparse
  have cap : 4*(k:ℝ)*(1+k)*c/q=η := by dsimp [c];field_simp
  rw [cap] at budget
  obtain ⟨_,dD⟩ := partial_degrees (by omega : r≤k) (by omega : 1≤r) u thin
  rw [order] at dD
  have dF (x : G) : degreeAt F x≤degreeAt F 1 := (degree_constant stable x 1).le
  have low : 2<(v.choose k:ℝ) := by
    have h := Nat.choose_le_choose k (show k+1≤v by omega)
    rw [Nat.choose_succ_self_right] at h
    exact_mod_cast (show 2<v.choose k by omega)
  apply resilient_label D F u f thin (by omega) (by omega) (by omega) dD dF _ _ hh _
  · rw [order];exact (div_lt_one (by linarith)).mpr low
  · simpa only [order] using budget
  · simpa only [order] using bv'

#print axioms image_charge_bound
#print axioms eventually_resilient
end
end Erdos722.ResilientOrbits
