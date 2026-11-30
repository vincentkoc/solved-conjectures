import Green27ProjectedUniquePairs
import Green27AffineSecantFibres

namespace Green27MinimalGraphRigidity

open Finset Green27AffineSecantFibres Green27ProjectedUniquePairs

variable {p : ℕ} [Fact p.Prime]

/-- A cardinality minimizer excludes every smaller admissible scalar image. -/
def Minimum (A : Finset (ZMod p)) : Prop :=
  2 ≤ A.card ∧ HasNoUniqueRepresentation A ∧
    ∀ T : Finset (ZMod p), 2 ≤ T.card → T.card < A.card → ¬ HasNoUniqueRepresentation T

/-- Every secant direction of a non-affine graph on a minimizer has a
parallel line too large for the two-fibre rectification criterion. -/
theorem rich {A : Finset (ZMod p)} (minim : Minimum A) (f : ZMod p → ZMod p)
    (map : Preserves A f) (nonaff : ∀ s b, ∃ z ∈ A, f z-s*z ≠ b)
    {n : ℕ} (threshold : 25^n < p) {s : ZMod p} (sec : Determined A f s) :
    ∃ b, n+1 ≤ (fibre A f s b).card := by
  classical
  let φ (x : ZMod p) := f x-s*x
  let T := A.image φ
  obtain ⟨x,hx,y,hy,ne,eq⟩ := sec
  have lt : T.card < A.card := lt_of_le_of_ne card_image_le (fun h =>
    ne (card_image_iff.mp h hx hy eq))
  obtain ⟨z,hz,zdiff⟩ := nonaff s (φ x)
  have two : 2 ≤ T.card := one_lt_card.mpr
    ⟨φ z,mem_image_of_mem _ hz,φ x,mem_image_of_mem _ hx,zdiff⟩
  obtain ⟨u,v,iso⟩ := (has_unique T).mp (minim.2.2 T two lt)
  obtain ⟨b,hb,bval⟩ := mem_image.mp iso.1
  obtain ⟨c,hc,cval⟩ := mem_image.mp iso.2.1
  by_contra! none
  let B := fibre A f s u
  let C := fibre A f s v
  have smallUnion : (B ∪ C).card ≤ 2*n := by
    have q := card_union_le B C
    have h₁ : B.card < n+1 := none u
    have h₂ : C.card < n+1 := none v
    omega
  have size : 5^(B ∪ C).card < p := calc
    _ ≤ 5^(2*n) := Nat.pow_le_pow_right (by decide) smallUnion
    _ = 25^n := by rw [pow_mul]; rfl
    _ < p := threshold
  have hm := Green27MixedSumMinimum.small B C
    ⟨b,mem_filter.mpr ⟨hb,bval⟩⟩ ⟨c,mem_filter.mpr ⟨hc,cval⟩⟩ size
  have mp : Preserves A φ := by
    intro a ha b hb c hc d hd eq
    have q := map a ha b hb c hc d hd eq
    dsimp [φ]
    linear_combination q - s*eq
  exact lift_pair mp iso hm minim.2.1

/-- A non-affine Freiman graph on a smallest set has quadratic logarithmic size,
in a finite form with an explicit five-bin threshold. -/
theorem triangular {A : Finset (ZMod p)} (minim : Minimum A) (f : ZMod p → ZMod p)
    (map : Preserves A f) (nonaff : ∀ s b, ∃ z ∈ A, f z-s*z ≠ b)
    {n : ℕ} (threshold : 25^n < p) : (n+1)*(n+2) ≤ 2*A.card := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp minim.1
  let s := (f x-f y)/(x-y)
  have eq := div_mul_cancel₀ (f x-f y) (sub_ne_zero.mpr ne)
  have sec : Determined A f s := by
    refine ⟨x,hx,y,hy,ne,?_⟩
    dsimp [s]
    linear_combination -eq
  exact rich_graph A f (n+1) ⟨s,sec⟩ nonaff (fun _ h => rich minim f map nonaff threshold h)

end Green27MinimalGraphRigidity

#print axioms Green27MinimalGraphRigidity.Minimum
#print axioms Green27MinimalGraphRigidity.rich
#print axioms Green27MinimalGraphRigidity.triangular
