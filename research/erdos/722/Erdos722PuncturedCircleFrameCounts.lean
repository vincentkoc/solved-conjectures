import Erdos722DescendingFrameMoments
import Erdos722PuncturedAgreementWeights

/-! Complete the first three punctured binomial moments using a fixed
ordered triple and all unused target labels. -/
namespace Erdos722.CircleAgreementSets
open Finset OnePoint CircleInterpolation SublinePencils SublineEmbeddings
open scoped Classical

def shortMultiplicity (N m : ℕ) : ℕ → ℕ
  | 0 => N*((N-1)*((N-2)*m))
  | 1 => (N-1)*((N-2)*m)
  | 2 => (N-2)*m
  | 3 => m
  | _ => 0

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem short_frame_count (ep : E≠⊤) (ec : 2<Fintype.card E) {k : ℕ} (small : k≤3) :
    uniformFrames (fullMaps E F) k (shortMultiplicity (Fintype.card (OnePoint L))
      (if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0) k) := by
  let N := Fintype.card (OnePoint L)
  let m := if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0
  have room : 3≤Fintype.card (OnePoint K) := by simpa using Fintype.card_le_of_embedding (standardFrame K)
  have t : uniformFrames (fullMaps E F) 3 m := ordered_triple_count E F ep ec
  have d : uniformFrames (fullMaps E F) 2 ((N-2)*m) := descend_frames _ (by omega) t
  have s : uniformFrames (fullMaps E F) 1 ((N-1)*((N-2)*m)) := descend_frames _ (by omega) d
  have z := descend_frames (k:=0) _ (by omega) s
  interval_cases k
  · simpa only [shortMultiplicity,Nat.sub_zero] using z
  · exact s
  · exact d
  · exact t

theorem punctured_moment (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (A : Finset (OnePoint K)) {k : ℕ} (small : k≤3) :
    (∑ v∈fullMaps E F,(A ∩ locus v u).card.choose k)=A.card.choose k*
      shortMultiplicity (Fintype.card (OnePoint L)) (if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0) k := by
  classical
  let D := fullMaps E F
  have same (v : OnePoint K ↪ OnePoint L) : A ∩ locus v u=agreements A (v : OnePoint K → OnePoint L) u := by
    ext x
    simp [locus,agreements]
  have one (X : Finset (OnePoint K)) (hx : X∈A.powersetCard k) :=
    frames_on_set D (short_frame_count E F ep ec small) X (mem_powersetCard.mp hx).2 u
  calc
    _ = ∑ v∈D,(agreements A (v : OnePoint K → OnePoint L) u).card.choose k := sum_congr rfl fun v _ ↦ by rw [same]
    _ = _ := (agreement_moment D (fun v ↦ (v : OnePoint K → OnePoint L)) A u k).trans ?_
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard]

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.shortMultiplicity
#print axioms Erdos722.CircleAgreementSets.short_frame_count
#print axioms Erdos722.CircleAgreementSets.punctured_moment
