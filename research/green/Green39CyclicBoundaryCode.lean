import Green39TemplateLossProfile

/-!
# Coding a prime cyclic set by its changes along one direction

A nonzero increment traverses the whole prime cyclic group. The membership at zero and
the set of sites where membership changes determine the entire set.
-/

open Finset Green39TemplateLossProfile
open scoped Pointwise

namespace Green39CyclicBoundaryCode

def boundary {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) : Finset (ZMod p) :=
  (T \ (d +ᵥ T)) ∪ ((d +ᵥ T) \ T)

theorem size {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) :
    (boundary T d).card=2*defect T d := by
  let U := d +ᵥ T
  have same : U.card=T.card := card_vadd_finset _ _
  have l := card_sdiff_add_card_inter T U
  have r := card_sdiff_add_card_inter U T
  rw [inter_comm U T,same] at r
  have overlap : (T ∩ U).card=T.addConvolution (-T) d := card_inter_vadd ..
  rw [overlap] at l r
  unfold boundary defect
  rw [card_union_of_disjoint (by
    exact disjoint_left.mpr (by intro x hx hy;exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1))]
  change (T\U).card+(U\T).card=_
  omega

private theorem edge {p : ℕ} (T : Finset (ZMod p)) (d x : ZMod p) :
    x+d∈boundary T d ↔ ((x+d∈T ∧ x∉T) ∨ (x∈T ∧ x+d∉T)) := by
  have h : x+d∈d +ᵥ T ↔ x∈T := by rw [add_comm x d];simp [← vadd_eq_add]
  simp [boundary,h]

private theorem decode {p : ℕ} [Fact p.Prime] {T U : Finset (ZMod p)} {d : ZMod p}
    (nz : d≠0) (mark : 0∈T ↔ 0∈U) (equal : boundary T d=boundary U d) : T=U := by
  have step (x : ZMod p) (h : x∈T ↔ x∈U) : x+d∈T ↔ x+d∈U := by
    have e : x+d∈boundary T d ↔ x+d∈boundary U d := by rw [equal]
    rw [edge,edge] at e;tauto
  have chain (i : ℕ) : i • d∈T ↔ i • d∈U := by
    induction i with
    | zero => simpa using mark
    | succ i ih => simpa only [succ_nsmul] using step (i • d) ih
  ext x
  have rep : (x/d).val • d=x := by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ nz]
  simpa only [rep] using chain (x/d).val

def code {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) := (decide (0∈T), boundary T d)

theorem injective {p : ℕ} [Fact p.Prime] {d : ZMod p} (nz : d≠0) :
    Function.Injective (fun T => code T d) := by
  intro T U eq
  have b := congrArg Prod.fst eq
  have e := congrArg Prod.snd eq
  apply decode nz _ e
  simpa [code] using b

#print axioms size
#print axioms injective

end Green39CyclicBoundaryCode
