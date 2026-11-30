import Green51SubsetExchangeAverages

/-! # Extending a bounded statistic from well-behaved samples on a slice -/

open scoped Pointwise

open Finset Green51UniformSliceConcentration
namespace Green51RootedSumsetInfluence
open scoped Classical
variable {ι : Type*} [DecidableEq ι]

def envelope (G : Finset (Finset ι)) (w : Finset ι→ℕ) (d : ℕ) (A : Finset ι) :=
  G.sup fun B => w B - d*(B\A).card

theorem envelope_eq (G : Finset (Finset ι)) (w : Finset ι→ℕ) (d : ℕ)
    (bound : ∀ A∈G, ∀ B∈G, w B ≤ w A+d*(B\A).card) {A : Finset ι} (good : A∈G) :
    envelope G w d A=w A := by
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun B hB => by have h := bound A good B hB;omega
  · have h := Finset.le_sup (f:=fun B : Finset ι => w B-d*(B\A).card) good
    simpa [envelope] using h

theorem envelope_cap (G : Finset (Finset ι)) (w : Finset ι→ℕ) (d s : ℕ)
    (cap : ∀ A∈G,w A≤ s) (B : Finset ι) : envelope G w d B ≤ s :=
  Finset.sup_le_iff.mpr fun A hA => (Nat.sub_le ..).trans (cap A hA)

theorem exchange_cost (R T : Finset ι) (x y : ι) :
    (R\insert y T).card ≤ (R\insert x T).card+1 := by
  have incl : R\insert y T ⊆ insert x (R\insert x T) := by
    intro z hz
    obtain ⟨zr,zn⟩ := mem_sdiff.mp hz
    by_cases eq : z=x
    · simp [eq]
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨zr,by simpa [eq] using (not_mem_subset (subset_insert y T) zn)⟩)
  exact (card_le_card incl).trans (card_insert_le ..)

theorem envelope_swap (G : Finset (Finset ι)) (w : Finset ι→ℕ) (d k : ℕ) (E : Finset ι) :
    swap_bound E k (fun A => (envelope G w d A:ℝ)) d := by
  intro T _ _ x _ y _
  have step (a b : ι) : envelope G w d (insert a T) ≤ envelope G w d (insert b T)+d := by
    apply Finset.sup_le_iff.mpr
    intro R hR
    have h := Finset.le_sup (f:=fun S : Finset ι => w S-d*(S\insert b T).card) hR
    change w R-d*(R\insert b T).card ≤ envelope G w d (insert b T) at h
    have e := Nat.mul_le_mul_left d (exchange_cost R T a b)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
  rw [abs_le]
  constructor
  · have h : (envelope G w d (insert y T):ℝ) ≤ envelope G w d (insert x T)+d := by exact_mod_cast step y x
    linarith
  · have h : (envelope G w d (insert x T):ℝ) ≤ envelope G w d (insert y T)+d := by exact_mod_cast step x y
    linarith

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.envelope
#print axioms Green51RootedSumsetInfluence.envelope_eq
#print axioms Green51RootedSumsetInfluence.envelope_cap
#print axioms Green51RootedSumsetInfluence.exchange_cost
#print axioms Green51RootedSumsetInfluence.envelope_swap
