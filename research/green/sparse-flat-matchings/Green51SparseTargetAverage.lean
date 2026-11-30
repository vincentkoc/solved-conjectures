import Green51SparseFlatWedges

/-! # Uniform first moments for the three covering obstructions -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical
variable {V X Y : Type*} [Fintype V] [AddCommGroup V] [DecidableEq V] [Fintype X] [Fintype Y]

theorem scaled_fraction {x q a H R : ℕ} (pos : 0 < q) (h : x*q ≤ a*H) (budget : R*a ≤ q) :
    R*x ≤ H := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    R*x*q = R*(x*q) := Nat.mul_assoc ..
    _ ≤ R*(a*H) := Nat.mul_le_mul_left R h
    _ = H*(R*a) := by ring
    _ ≤ H*q := Nat.mul_le_mul_left H budget

theorem family_fraction {ι α : Type*} [DecidableEq α] (I : Finset ι) (B : ι → Finset α)
    {q a H R : ℕ} (pos : 0 < q) (h : ∀ i ∈ I, (B i).card*q ≤ a*H) (budget : R*I.card*a ≤ q) :
    R*(I.biUnion B).card ≤ H := by
  apply scaled_fraction pos (a:=I.card*a)
  · simpa [Nat.mul_assoc] using scaled_union_le I B q (a*H) h
  · simpa [Nat.mul_assoc] using budget

theorem crowded_count (e : V ≃ X × Y) (U : Finset V) (b : ℕ) {u : ℕ} (hu : U.card ≤ u) :
    (crowding e U b).card * Fintype.card Y ^ b ≤
      (Fintype.card V * u^b) * Fintype.card Y ^ Fintype.card X := by
  have h (v : V) : (many_in e (U.image (· - v)) b).card * Fintype.card Y ^ b ≤
      u^b * Fintype.card Y ^ Fintype.card X :=
    (many_in_count e _ b).trans (Nat.mul_le_mul_right _ ((Nat.choose_le_pow ..).trans
      (Nat.pow_le_pow_left (card_image_le.trans hu) _)))
  simpa [crowding,Nat.mul_assoc] using scaled_union_le univ _ _ _ (fun v _ => h v)

theorem wedge_count (e : V ≃ X × Y) (U : Finset V) (b : ℕ) {u : ℕ} (hu : U.card ≤ u) :
    (packing_hits e (wedge_set (sum_edges univ U)) b).card * Fintype.card Y ^ (b*3) ≤
      (Fintype.card V * u^2)^b * Fintype.card Y ^ Fintype.card X := by
  have w := pack_probability e (wedge_set (sum_edges univ U)) b 3
    (fun z hz => wedge_size (fun y hy => (edge_shape hy).2.1) hz)
  apply w.trans (Nat.mul_le_mul_right _ ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left ?_ _)))
  exact (wedge_universe U).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2))

theorem matching_count (e : V ≃ X × Y) (U : Finset V) (t a : ℕ)
    (enough : Fintype.card V * U.card ≤ a*t) :
    (packing_hits e (sum_edges univ U) t).card * Fintype.card Y^(t*2) ≤
      (3*a)^t * Fintype.card Y ^ Fintype.card X := by
  exact (pack_probability e (sum_edges univ U) t 2 (fun w hw => (edge_shape hw).2.1)).trans
    (Nat.mul_le_mul_right _ (choose_linear _ _ _ ((edge_universe _).trans enough)))

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.scaled_fraction
#print axioms Green51SparseFlatMatchings.family_fraction
#print axioms Green51SparseFlatMatchings.crowded_count
#print axioms Green51SparseFlatMatchings.wedge_count
#print axioms Green51SparseFlatMatchings.matching_count
