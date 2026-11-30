import Erdos722CriticalBlockPairRows
import Erdos722PermutationUnionTargets

/-! The two point charges at the critical size: source and target incidence
both save one power of the order for every overlap size. -/
namespace Erdos722.CriticalDirections
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def width (r : ℕ) : Option (Fin r) → ℕ
  | none => 2*r
  | some t => 4*r-t.val

def sourceRows (r : ℕ) (D : Finset (Finset X)) : Option (Fin r) → Finset (Finset X)
  | none => D
  | some t => joinedRows D D t.val

def destinationRows (r : ℕ) (S : Finset (Perm X)) : Option (Fin r) → Finset (Finset X)
  | none => S.biUnion (fun s => stableBlocks s (2*r))
  | some t => S.biUnion (fun s => unionTargets s (2*r) t.val)

def incidenceFactor (r : ℕ) := (r+1) + 2^(2*r+1)

theorem width_bounds {r : ℕ} (hr : 1≤r) (l : Option (Fin r)) : 1≤width r l ∧ width r l≤4*r := by
  cases l with
  | none => dsimp [width]; omega
  | some t => have := t.isLt; dsimp [width]; omega

omit [Fintype X] in
theorem source_width {r : ℕ} {D : Finset (Finset X)} (u : ∀ A∈D,A.card=2*r)
    (l : Option (Fin r)) (W : Finset X) (hw : W ∈ sourceRows r D l) : W.card=width r l := by
  cases l with
  | none => exact u W hw
  | some t => simpa only [width,show 2*(2*r)=4*r by omega] using joinedRows_uniform u hw

theorem destination_width (r : ℕ) (S : Finset (Perm X)) (l : Option (Fin r)) (W : Finset X)
    (hw : W ∈ destinationRows r S l) : W.card=width r l := by
  cases l with
  | none =>
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hw
    exact ((stableBlocks_spec ..).mp hs).1
  | some t =>
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hw
    simpa only [width,show 2*(2*r)=4*r by omega] using unionTargets_uniform hs

private theorem coefficient_bounds (r : ℕ) :
    r+1 ≤ incidenceFactor r ∧ 2^(2*r) ≤ incidenceFactor r ∧ 2^(2*r)*2 ≤ incidenceFactor r := by
  unfold incidenceFactor
  rw [pow_succ]
  omega

theorem source_incidence {r : ℕ} (hr : 1≤r) (D : Finset (Finset X)) (u : ∀ A∈D,A.card=2*r)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (S : Finset (Perm X))
    (free : ∀ s∈S,∀ x,s x≠x) (l : Option (Fin r)) (x : X) :
    (pointRows (sourceRows r D l) x).card*(destinationRows r S l).card ≤
      S.card*incidenceFactor r*(Fintype.card X)^(width r l-1) := by
  let v := Fintype.card X
  have vp : 1≤v := @Fintype.card_pos X _ ⟨x⟩
  have rk : r≤2*r := by omega
  cases l with
  | none =>
    have b := list_card S (fun s => stableBlocks s (2*r)) ((r+1)*v^r)
      (fun s hs => stableBlocks_count s (free s hs) r vp)
    calc
      _ ≤ v^(r-1)*(S.card*((r+1)*v^r)) := Nat.mul_le_mul (packing_point_card u thin rk hr x) b
      _ = S.card*(r+1)*v^(2*r-1) := by rw [show 2*r-1=r-1+r by omega,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (coefficient_bounds r).1)
  | some t =>
    have ht := t.isLt
    have b := list_card S (fun s => unionTargets s (2*r) t.val) (v^(2*r))
      (fun s _ => unionTargets_card s _ _)
    calc
      _ ≤ (v^(r-1)*(2^(2*r)*v^(r-t.val)))*(S.card*v^(2*r)) :=
        Nat.mul_le_mul (joinedRows_point_card u thin rk hr x) b
      _ = S.card*2^(2*r)*v^(4*r-t.val-1) := by
        rw [show 4*r-t.val-1=(r-1)+(r-t.val)+2*r by omega,pow_add,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (coefficient_bounds r).2.1)

theorem destination_incidence {r : ℕ} (hr : 1≤r) (D : Finset (Finset X)) (u : ∀ A∈D,A.card=2*r)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (S : Finset (Perm X))
    (free : ∀ s∈S,∀ x,s x≠x) (l : Option (Fin r)) (x : X) :
    (sourceRows r D l).card*(pointRows (destinationRows r S l) x).card ≤
      S.card*incidenceFactor r*(Fintype.card X)^(width r l-1) := by
  let v := Fintype.card X
  have rk : r≤2*r := by omega
  cases l with
  | none =>
    have b := list_point_card S (fun s => stableBlocks s (2*r)) ((r+1)*v^(r-1)) x
      (fun s hs => stableBlocks_point_count s (free s hs) r x)
    calc
      _ ≤ v^r*(S.card*((r+1)*v^(r-1))) := Nat.mul_le_mul (packing_card u thin rk) b
      _ = S.card*(r+1)*v^(2*r-1) := by rw [show 2*r-1=r+(r-1) by omega,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (coefficient_bounds r).1)
  | some t =>
    have ht := t.isLt
    have b := list_point_card S (fun s => unionTargets s (2*r) t.val) (2*v^(2*r-1)) x
      (fun s _ => unionTargets_point_card s _ _ x)
    have a := (joinedRows_card (D₀:=D) (fun _ h => h) u thin rk (t:=t.val)).trans
      (Nat.mul_le_mul_right _ (packing_card u thin rk))
    calc
      _ ≤ (v^r*(2^(2*r)*v^(r-t.val)))*(S.card*(2*v^(2*r-1))) := Nat.mul_le_mul a b
      _ = S.card*(2^(2*r)*2)*v^(4*r-t.val-1) := by
        rw [show 4*r-t.val-1=r+(r-t.val)+(2*r-1) by omega,pow_add,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (coefficient_bounds r).2.2)

#print axioms width_bounds
#print axioms source_width
#print axioms destination_width
#print axioms source_incidence
#print axioms destination_incidence
end
end Erdos722.CriticalDirections
