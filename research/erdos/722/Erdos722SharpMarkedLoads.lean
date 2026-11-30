import Erdos722CriticalLoadLimits
import Erdos722CriticalAdjacencyLinks

/-! Exact leading charges for a stable block and for two disjoint blocks,
after allowing up to one prescribed direction per point. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv CriticalDirections HigherRegularPacking
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

def mass (v k t a b : ℕ) : ℝ := (v:ℝ)*a*b/(orbitSize v k k t:ℝ)

theorem mass_weight (v k t a b : ℕ) :
    mass v k t a b=(v:ℝ)*((a:ℝ)*b*rowWeight v k t) := by
  simp only [mass,rowWeight,div_eq_mul_inv,mul_assoc]

theorem stable_masses {r : ℕ} (hr : 1≤r) (D : Finset (Finset X))
    (u : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (s : Perm X) (free : ∀ x,s x≠x) (x : X) :
    let v := Fintype.card X
    let k := 2*r
    let P := diagonal D
    let Q := diagonal (stableBlocks s k)
    mass v k k (through P x).card Q.card≤stableLoad v r ∧
      mass v k k P.card (through Q x).card≤stableLoad v r := by
  let v := Fintype.card X
  let k := 2*r
  let d := capacity v k r
  let T := stableBlocks s k
  have pos : 1≤v := @Fintype.card_pos X _ ⟨x⟩
  obtain ⟨dh,pdh⟩ := sharp_capacity hr (by dsimp [k];omega : r≤k) D u thin
  have q : ((diagonal T).card:ℝ)≤stableBound v r := by
    exact_mod_cast (diagonal_count T).trans (stable_count s free r pos)
  have qp : ((through (diagonal T) x).card:ℝ)≤stableBound v (r-1) := by
    exact_mod_cast (diagonal_point T x).trans (stable_point_count s free r x)
  have p : ((diagonal D).card:ℝ)≤d := (by exact_mod_cast diagonal_count D :
    ((diagonal D).card:ℝ)≤D.card) |>.trans dh
  have pp : (v:ℝ)*(through (diagonal D) x).card≤k*d := by
    apply le_trans _ (pdh x)
    gcongr
    exact_mod_cast diagonal_point D x
  have o : orbitSize v k k k=v.choose k := by simp [orbitSize]
  have dn : 0≤d := by dsimp [d,capacity];positivity
  let a : ℝ := (k:ℝ)*stableBound v r
  let b : ℝ := (v:ℝ)*stableBound v (r-1)
  constructor
  · change (v:ℝ)*(through (diagonal D) x).card*(diagonal T).card/(orbitSize v k k k:ℝ)≤d*max a b/(v.choose k:ℝ)
    rw [o]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ((k:ℝ)*d)*stableBound v r := mul_le_mul pp q (by positivity) (by positivity)
      _ = d*a := by dsimp [a];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left ..) dn
  · change (v:ℝ)*(diagonal D).card*(through (diagonal T) x).card/(orbitSize v k k k:ℝ)≤d*max a b/(v.choose k:ℝ)
    rw [o]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (v:ℝ)*d*stableBound v (r-1) := by gcongr
      _ = d*b := by dsimp [b];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) dn

theorem disjoint_masses {r : ℕ} (hr : 1≤r) (room : 4*r≤Fintype.card X) (D : Finset (Finset X))
    (u : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (s : Perm X) (x : X) :
    let v := Fintype.card X
    let k := 2*r
    let P := pairs D D 0
    let Q := targetPairs s k 0
    mass v k 0 (through P x).card Q.card≤disjointLoad v r ∧
      mass v k 0 P.card (through Q x).card≤disjointLoad v r := by
  let v := Fintype.card X
  let k := 2*r
  let d := capacity v k r
  let P := pairs D D 0
  let Q := targetPairs s k 0
  have rk : r≤k := by dsimp [k];omega
  have kp : 1≤k := by omega
  have hk : k≤v-k := by dsimp [v,k];omega
  have cv : (0:ℝ)<v.choose k := by exact_mod_cast Nat.choose_pos (show k≤v by omega)
  have cv' : (0:ℝ)<(v-k).choose k := by exact_mod_cast Nat.choose_pos hk
  have dn : 0≤d := by dsimp [d,capacity];positivity
  obtain ⟨dh,pdh⟩ := sharp_capacity hr rk D u thin
  have pc (A : Finset X) (_ : A∈D) : (D.filter (fun B => (B∩A).card=0)).card≤D.card :=
    card_filter_le ..
  have p : (P.card:ℝ)≤d^2 := by
    have h := pair_count (F:=D) pc
    apply (show (P.card:ℝ)≤(D.card:ℝ)*D.card by exact_mod_cast h).trans
    rw [pow_two];exact mul_le_mul dh dh (by positivity) dn
  have pp : (v:ℝ)*(through P x).card≤2*k*d^2 := by
    have h : ((through P x).card:ℝ)≤2*(degrees D x).card*D.card := by exact_mod_cast pair_point_count x pc
    calc
      _ ≤ (v:ℝ)*(2*(degrees D x).card*D.card) := by gcongr
      _ = 2*((v:ℝ)*(degrees D x).card)*D.card := by ring
      _ ≤ 2*((k:ℝ)*d)*d := mul_le_mul (mul_le_mul_of_nonneg_left (pdh x) (by norm_num)) dh (by positivity) (by positivity)
      _ = _ := by ring
  have q : (Q.card:ℝ)≤v.choose k := by
    have h := (target_count s k 0).trans (card_filter_le (univ.powersetCard k) _)
    simpa only [card_powersetCard,card_univ,Q,v] using (show (Q.card:ℝ)≤((univ : Finset X).powersetCard k).card by exact_mod_cast h)
  have qp : (v:ℝ)*(through Q x).card≤2*k*(v.choose k:ℝ) := by
    have h := (target_point s k 0 x).trans (Nat.add_le_add (seeds_single s (t:=0) kp x)
      (seeds_single s (t:=0) kp (s.symm x)))
    have id : v.choose k*k=v*(v-1).choose (k-1) := by simpa using (Nat.choose_mul (n:=v) (k:=k) (s:=1) kp)
    have nat : v*(through Q x).card≤2*k*v.choose k := by
      calc
        _ ≤ v*((v-1).choose (k-1)+(v-1).choose (k-1)) := Nat.mul_le_mul_left v h
        _ = 2*(v*(v-1).choose (k-1)) := by ring
        _ = _ := by rw [←id];ring
    exact_mod_cast nat
  have o : orbitSize v k k 0=v.choose k*(v-k).choose k := by simp [orbitSize]
  have enough (a b : ℕ) (h : (v:ℝ)*a*b≤(2*k*d^2)*(v.choose k:ℝ)) :
      mass v k 0 a b≤disjointLoad v r := by
    change (v:ℝ)*a*b/(orbitSize v k k 0:ℝ)≤2*(k:ℝ)*d^2/((v-k).choose k:ℝ)
    rw [o,Nat.cast_mul,div_mul_eq_div_div,div_le_div_iff_of_pos_right cv',div_le_iff₀ cv]
    exact h
  constructor
  · exact enough _ _ (mul_le_mul pp q (by positivity) (by positivity))
  · apply enough
    calc
      _ = (P.card:ℝ)*((v:ℝ)*(through Q x).card) := by ring
      _ ≤ d^2*(2*k*(v.choose k:ℝ)) := mul_le_mul p qp (by positivity) (by positivity)
      _ = _ := by ring

#print axioms mass_weight
#print axioms stable_masses
#print axioms disjoint_masses
end
end Erdos722.CriticalOrbitPacking
