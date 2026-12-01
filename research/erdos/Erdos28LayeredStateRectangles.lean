import Erdos28PaddedDigitRectangles

/-! A nonuniform, possibly nondeterministic program reads one of the
fixed-width radix blocks per layer. Only the intermediate state sequence
is recorded. Its permitted words form one Cartesian product. -/

open Finset AdditiveCombinatorics Erdos28PaddedDigitRectangles

namespace Erdos28LayeredStateRectangles

variable {B n : ℕ} {Q : Type*} [Fintype Q]

structure Program (B n : ℕ) (Q : Type*) where
  start : Q
  step : Fin n → Q → Fin B → Q → Prop
  finish : Q → Fin B → Prop

def before (P : Program B n Q) (σ : Fin n → Q) : Fin (n+1) → Q := Fin.cases P.start σ

def run (P : Program B n Q) (σ : Fin n → Q) (x : Fin (n+1) → Fin B) : Prop :=
  (∀ i : Fin n,P.step i (before P σ i.castSucc) (x i.castSucc) (σ i)) ∧
    P.finish (before P σ (Fin.last n)) (x (Fin.last n))

noncomputable def box (P : Program B n Q) (σ : Fin n → Q) : Fin (n+1) → Finset (Fin B) := by
  classical
  exact Fin.lastCases (univ.filter (P.finish (before P σ (Fin.last n))))
    (fun i => univ.filter (fun a => P.step i (before P σ i.castSucc) a (σ i)))

omit [Fintype Q] in
theorem run_iff (P : Program B n Q) (σ : Fin n → Q) (x : Fin (n+1) → Fin B) :
    run P σ x ↔ ∀ i,x i∈box P σ i := by
  classical
  constructor
  · intro h i
    induction i using Fin.lastCases with
    | last => simpa [box] using h.2
    | cast i => simpa [box] using h.1 i
  · intro h
    exact ⟨fun i => by simpa [box] using h i.castSucc,by simpa [box] using h (Fin.last n)⟩

noncomputable def window (A : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter (·∈A)

theorem mem_window {A : Set ℕ} {X z : ℕ} : z∈window A X ↔ z<X ∧ z∈A := by
  classical
  simp [window]

theorem width_bound (P : Program B n Q) (A : Set ℕ)
    (recognizes : ∀ x,number x∈A ↔ ∃ σ,run P σ x)
    (h : ℕ) (cap : ∀ z < 2*B^(n+1),sumRep A z < 2^(h+1)) (hb : 1 ≤ B) :
    (window A (B^(n+1))).card ≤ (Fintype.card Q)^n * B^h := by
  classical
  let R := fun σ => (Fintype.piFinset (box P σ)).image number
  have sub : window A (B^(n+1)) ⊆ univ.biUnion R := by
    intro z hz
    obtain ⟨lt,mem⟩ := mem_window.mp hz
    let x : Fin (n+1) → Fin B := finFunctionFinEquiv.symm ⟨z,lt⟩
    have ex : number x=z := by simp [x,number]
    have hmem : number x∈A := ex.symm ▸ mem
    obtain ⟨σ,r⟩ := (recognizes x).mp hmem
    exact mem_biUnion.mpr ⟨σ,mem_univ _,mem_image.mpr ⟨x,Fintype.mem_piFinset.mpr ((run_iff P σ x).mp r),ex⟩⟩
  calc
    _ ≤ (univ.biUnion R).card := card_le_card sub
    _ ≤ ∑ σ,(R σ).card := card_biUnion_le
    _ ≤ ∑ _σ : Fin n → Q,B^h := by
      apply sum_le_sum
      intro σ _
      exact card_image_le.trans (bounded_volume A (box P σ)
        (fun x hx => (recognizes x).mpr ⟨σ,(run_iff P σ x).mpr hx⟩) h cap hb)
    _ = _ := by simp

end Erdos28LayeredStateRectangles
