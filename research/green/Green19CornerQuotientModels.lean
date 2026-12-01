import Green19RoundedCornerBounds
import Green19QuotientTransversalCounts

/-! A quotient transversal attains the rounded all-directions bound exactly. -/

open Finset Green19RoundedCornerBounds Green19AggregateCornerCount Green19AllDirectionCollisions
open Green19QuotientTransversalCounts Green19TripartiteHoleClosure Green19FiniteWedgeCounts

namespace Green19CornerQuotientModels

variable {G Q : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Q]

noncomputable def occupied (φ : G →+ Q) (σ : Q → Q) : Finset (G × G) :=
  open scoped Classical in univ.filter (fun p => ¬cells φ σ p.1 p.2)

omit [DecidableEq G] in
theorem holes_model (φ : G →+ Q) (σ : Q → Q) : hole (occupied φ σ)=cells φ σ := by
  classical
  funext x y
  simp [hole,occupied]

theorem sharp (φ : G →+ Q) (hf : Function.Surjective φ) (σ : Q → Q)
    (hi : Function.Bijective σ) (hs : Function.Bijective (fun x => x+σ x)) :
    let A := occupied φ σ
    let h := multiplicity φ 0
    size (hole A)=Fintype.card G*h ∧
    count A = lower (Fintype.card G) (size (hole A)) h 0 ∧
    ∀ A' : Finset (G × G), A'.card=A.card → count A ≤ count A' := by
  classical
  let A := occupied φ σ
  let m := multiplicity φ 0
  have id : hole A = cells φ σ := holes_model _ _
  obtain ⟨r,c,d⟩ := lines φ hf σ hi hs
  have sz : size (hole A)=(Fintype.card G:ℤ)*m := by
    simp only [size,id,r,sum_const,card_univ,nsmul_eq_mul,m]
  have bal : Balanced (hole A) m := by
    rw [id]
    exact ⟨fun x => Or.inl (r x),fun y => Or.inl (c y),fun z => Or.inl (d z)⟩
  have cl : Closed (hole A) := by rw [id]; exact closed φ σ hi.injective hs.injective
  have eq := (equality A m 0 (by simpa using sz)).2 ⟨bal,cl⟩
  refine ⟨sz,eq,?_⟩
  intro A' ha
  have m' : size (hole A')=size (hole A) := by rw [size_holes,size_holes,ha]
  rw [eq,← m']
  exact bound A' m 0 (by rw [m',sz,add_zero])

end Green19CornerQuotientModels
