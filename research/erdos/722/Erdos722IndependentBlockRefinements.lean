import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Independent Steiner refinements of the blocks of a master design -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section
variable {V : Type*}

/-- A Steiner system whose point set is the carrier, with blocks still represented on the ambient points. -/
def Local (P : Finset V) (F : Finset (Finset V)) (t k : ℕ) : Prop :=
  (∀ C ∈ F, C ⊆ P ∧ C.card = k) ∧
  ∀ T : Finset V, T ⊆ P → T.card = t → ∃! C, C ∈ F ∧ T ⊆ C

theorem unique_carrier {M : Finset (Finset V)} {t m : ℕ} (h : M.IsBlockDesign t m)
    {C P Q : Finset V} (hc : t ≤ C.card) (hp : P∈M) (hq : Q∈M)
    (cp : C⊆P) (cq : C⊆Q) : P=Q := by
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq hc
  exact (h.2 T card).unique ⟨hp,sub.trans cp⟩ ⟨hq,sub.trans cq⟩

/-- Distinct master blocks cannot produce the same local block as soon as it has at least t points. -/
theorem disjoint_options {M : Finset (Finset V)} {t k m : ℕ} (h : M.IsBlockDesign t m)
    (tk : t≤k) {P Q : Finset V} (hp : P∈M) (hq : Q∈M) (ne : P≠Q) :
    Disjoint (P.powersetCard k) (Q.powersetCard k) := by
  apply disjoint_left.mpr
  intro C hP hQ
  exact ne (unique_carrier h ((mem_powersetCard.mp hP).2.symm ▸ tk) hp hq
    (mem_powersetCard.mp hP).1 (mem_powersetCard.mp hQ).1)

variable [DecidableEq V]

def refineBlocks (M : Finset (Finset V)) (F : Finset V → Finset (Finset V)) :=
  M.biUnion F

theorem refine_isBlockDesign {M : Finset (Finset V)} {t k m : ℕ} (h : M.IsBlockDesign t m)
    (F : Finset V → Finset (Finset V)) (localDesign : ∀ P∈M,Local P (F P) t k) :
    (refineBlocks M F).IsBlockDesign t k := by
  constructor
  · intro C hc
    obtain ⟨P,hp,hC⟩ := mem_biUnion.mp hc
    exact ((localDesign P hp).1 C hC).2
  · intro T ht
    obtain ⟨P,⟨hp,sub⟩,unique⟩ := h.2 T ht
    obtain ⟨C,⟨hc,tc⟩,one⟩ := (localDesign P hp).2 T sub ht
    refine ⟨C,⟨mem_biUnion.mpr ⟨P,hp,hc⟩,tc⟩,?_⟩
    rintro B ⟨hb,tb⟩
    obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp hb
    have eq := unique Q ⟨hq,tb.trans ((localDesign Q hq).1 B bq).1⟩
    subst Q
    exact one B ⟨bq,tb⟩

theorem refine_card {M : Finset (Finset V)} {t k m b : ℕ} (h : M.IsBlockDesign t m)
    (tk : t≤k) (F : Finset V → Finset (Finset V)) (localDesign : ∀ P∈M,Local P (F P) t k)
    (size : ∀ P∈M,(F P).card=b) : (refineBlocks M F).card=M.card*b := by
  unfold refineBlocks
  rw [card_biUnion]
  · simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_congr (s₁:=M) rfl size
  · intro P hp Q hq ne
    exact (disjoint_options h tk hp hq ne).mono
      (fun C hc => mem_powersetCard.mpr ((localDesign P hp).1 C hc))
      (fun C hc => mem_powersetCard.mpr ((localDesign Q hq).1 C hc))

#print axioms refine_isBlockDesign
#print axioms refine_card
end
end Erdos722.BlockRefinements
