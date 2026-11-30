import Erdos722CriticalRankBudget

/-! Three types of collisions: a stable block, two disjoint blocks, or two
different blocks whose intersection is positive and smaller than the rank. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv CriticalDirections HigherRegularPacking
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev Kind (r : ℕ) := Option (Option (Fin (r-1)))

def trace (r : ℕ) : Kind r → ℕ
  | none => 2*r
  | some none => 0
  | some (some i) => i.val+1

def sources (r : ℕ) (D : Finset (Finset X)) (i : Kind r) : Finset (Mark X) :=
  match i with
  | none => diagonal D
  | some _ => pairs D D (trace r i)

def targets (r : ℕ) (s : Perm X) (i : Kind r) : Finset (Mark X) :=
  match i with
  | none => diagonal (stableBlocks s (2*r))
  | some _ => targetPairs s (2*r) (trace r i)

def ceiling (v r : ℕ) : Kind r → ℝ
  | none => stableLoad v r
  | some none => disjointLoad v r
  | some (some _) => (remainderWeight r:ℝ)/v

theorem ceiling_sum (v r : ℕ) : ∑ i : Kind r,ceiling v r i=totalLoad v r := by
  rw [Fintype.sum_option,Fintype.sum_option]
  simp [ceiling,totalLoad,nsmul_eq_mul,mul_div_assoc,add_assoc]

omit [Fintype X] in
theorem sources_profile {r : ℕ} {D : Finset (Finset X)} (u : ∀ A∈D,A.card=2*r) :
    ∀ i : Kind r,∀ a∈sources r D i,profile a=(2*r,2*r,trace r i) := by
  rintro (_|i) ⟨A,B⟩ h
  · obtain ⟨U,hU,eq⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp [profile,trace,u U hU]
  · obtain ⟨ha,hb,ht⟩ := (mem_pairs ..).mp h
    simp only [profile,u A ha,u B hb,ht]

theorem targets_profile (r : ℕ) (s : Perm X) :
    ∀ i : Kind r,∀ b∈targets r s i,profile b=(2*r,2*r,trace r i) := by
  rintro (_|i) b hb
  · obtain ⟨U,hu,rfl⟩ := mem_image.mp hb
    simp [profile,trace,((stableBlocks_spec ..).mp hu).1]
  · obtain ⟨U,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨hs,ht⟩ := mem_filter.mp hu
    simp only [shifted,profile,card_map,(mem_powersetCard.mp hs).2,ht]

theorem distinct_index {r t : ℕ} (tr : t<r) :
    ∃ j : Option (Fin (r-1)),trace r (some j)=t := by
  cases t with
  | zero => exact ⟨none,rfl⟩
  | succ t => exact ⟨some ⟨t,by omega⟩,rfl⟩

theorem small_weight {v r : ℕ} (hr : 2≤r) (room : 4*r≤v) (i : Kind r) :
    2*rowWeight v (2*r) (trace r i)<1 := by
  let k := 2*r
  let t := trace r i
  have tk : t≤k := by
    cases i with
    | none => exact le_rfl
    | some i =>
      cases i with
      | none => exact Nat.zero_le _
      | some j => have := j.isLt;dsimp [t,trace,k];omega
  have lb : 2<v.choose k := by
    have h := Nat.choose_le_choose k (show k+1≤v by dsimp [k];omega)
    rw [Nat.choose_succ_self_right] at h
    dsimp [k] at h ⊢
    omega
  have pos : 0<k.choose t*(v-k).choose (k-t) := Nat.mul_pos (Nat.choose_pos tk) (Nat.choose_pos (by dsimp [k];omega))
  have h : 2<orbitSize v k k t := lb.trans_le (Nat.le_mul_of_pos_right _ pos)
  change 2*((orbitSize v k k t:ℝ))⁻¹<1
  rw [←div_eq_mul_inv,div_lt_one (by exact_mod_cast (show 0<orbitSize v k k t by omega))]
  exact_mod_cast h

theorem incidence_ceiling {r : ℕ} (hr : 2≤r)
    (large : 8*r≤Fintype.card X) (room : 3*binomialFactor (4*r)≤Fintype.card X)
    (D : Finset (Finset X)) (u : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (s : Perm X) (free : ∀ y,s y≠y) (x : X) (i : Kind r) :
    let v := Fintype.card X
    let P := sources r D i
    let Q := targets r s i
    mass v (2*r) (trace r i) (through P x).card Q.card≤ceiling v r i ∧
      mass v (2*r) (trace r i) P.card (through Q x).card≤ceiling v r i := by
  cases i with
  | none => exact stable_masses (by omega) D u thin s free x
  | some i =>
    cases i with
    | none => exact disjoint_masses (by omega) (by omega) D u thin s x
    | some j =>
      have := j.isLt
      exact middle_masses hr (Nat.succ_pos _) (by omega) large room D u thin s free x

theorem sum_directions {Y : Type*} {v r : ℕ} (S : Finset Y) (hS : S.card≤v) (pos : 0<v)
    (f : S × Kind r → ℝ) (h : ∀ i,(v:ℝ)*f i≤ceiling v r i.2) :
    ∑ i,f i≤totalLoad v r := by
  have vp : (0:ℝ)<v := by exact_mod_cast pos
  calc
    _ = ∑ s : S, ∑ i : Kind r,f (s,i) := Fintype.sum_prod_type _
    _ ≤ ∑ _s : S,totalLoad v r/v := by
      apply sum_le_sum
      intro s _
      apply (le_div_iff₀ vp).mpr
      rw [mul_comm,mul_sum,←ceiling_sum]
      exact sum_le_sum (fun j _ => h (s,j))
    _ = S.card*(totalLoad v r/v) := by simp [nsmul_eq_mul]
    _ ≤ (v:ℝ)*(totalLoad v r/v) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (div_nonneg (totalLoad_nonneg ..) vp.le)
    _ = _ := by field_simp

#print axioms ceiling_sum
#print axioms sources_profile
#print axioms targets_profile
#print axioms small_weight
#print axioms incidence_ceiling
#print axioms sum_directions
end
end Erdos722.CriticalOrbitPacking
