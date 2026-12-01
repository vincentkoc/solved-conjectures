import Erdos722PuncturedCircleFrameCounts
import Erdos722LowAgreementBinInversion

/-! The complete distance enumerator on an arbitrary puncture is
computable from the source sublines and three target frame factors. -/
namespace Erdos722.CircleAgreementSets
open Finset OnePoint CircleInterpolation SublinePencils TwoPunctures
open scoped Classical

def completeHistogram (n : ℕ) (M H : ℕ → ℕ) (j : ℕ) : ℕ :=
  let T := fun k ↦ ∑ i∈range n,H (3+i)*(3+i).choose k
  let b₂ := M 2-T 2
  let b₁ := M 1-(2*b₂+T 1)
  match j with
  | 0 => M 0-(b₁+b₂+T 0)
  | 1 => b₁
  | 2 => b₂
  | i+3 => H (i+3)

theorem complete_from_moments {V : Type*} (D : Finset V) (f : V → ℕ) (n : ℕ) (M H : ℕ → ℕ)
    (bound : ∀ v∈D,f v≤n) (moments : ∀ k≤2,(∑ v∈D,(f v).choose k)=M k)
    (all : ∀ i,binSize D f (3+i)=H (3+i)) (j : ℕ) :
    binSize D f j=completeHistogram n M H j := by
  have low := recover_small_bins D f n bound M H moments all
  match j with
  | 0 => exact low.2.2
  | 1 => exact low.2.1
  | 2 => exact low.1
  | i+3 => simpa only [completeHistogram,Nat.add_comm 3 i] using all i

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

noncomputable def highProfile (A : Finset (OnePoint K)) (j : ℕ) :=
  ∑ C∈univ.filter (fun C ↦ isSubfieldLine C ∧ (A ∩ C).card=j),lineWeight C

variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem punctured_spectrum (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hu : u∈fullMaps E F) (A : Finset (OnePoint K)) (j : ℕ) :
    ((fullMaps E F).filter (fun v ↦ (A ∩ locus v u).card=j)).card=
      completeHistogram A.card (fun k ↦ A.card.choose k*shortMultiplicity (Fintype.card (OnePoint L))
        (if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0) k) (highProfile A) j := by
  let D := fullMaps E F
  let f := fun v : OnePoint K ↪ OnePoint L ↦ (A ∩ locus v u).card
  let M := fun k ↦ A.card.choose k*shortMultiplicity (Fintype.card (OnePoint L))
    (if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0) k
  have all (i : ℕ) : binSize D f (3+i)=highProfile A (3+i) := punctured_high_count E F ep ec u hu A _ (by omega)
  exact complete_from_moments D f A.card M (highProfile A) (fun _ _ ↦ card_le_card inter_subset_left)
    (fun k hk ↦ punctured_moment E F ep ec u A (k:=k) (by omega)) all j

theorem planted_invariance (ep : E≠⊤) (ec : 2<Fintype.card E) {u w : OnePoint K ↪ OnePoint L}
    (hu : u∈fullMaps E F) (hw : w∈fullMaps E F) (A : Finset (OnePoint K)) (j : ℕ) :
    ((fullMaps E F).filter (fun v ↦ (A ∩ locus v u).card=j)).card=
      ((fullMaps E F).filter (fun v ↦ (A ∩ locus v w).card=j)).card :=
  (punctured_spectrum E F ep ec u hu A j).trans (punctured_spectrum E F ep ec w hw A j).symm

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.completeHistogram
#print axioms Erdos722.CircleAgreementSets.complete_from_moments
#print axioms Erdos722.CircleAgreementSets.highProfile
#print axioms Erdos722.CircleAgreementSets.punctured_spectrum
#print axioms Erdos722.CircleAgreementSets.planted_invariance
