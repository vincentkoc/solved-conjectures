import Erdos722PencilEmbeddingTransport
import Erdos722OddReciprocalSubfields

/-! Normalizing three points identifies the finite part of the image
with a subfield of the target. Only the pencils at infinity and zero are used. -/
namespace Erdos722.SublineEmbeddings
open OnePoint SublinePencils Matrix HoleGeometry
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

theorem normalized_range_subfield
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (c : F) (c0 : c≠0) (c1 : c≠1) (d : H) (d0 : d≠0) (d1 : d≠1)
    (u : OnePoint K ↪ OnePoint L) (hi : u ∞=∞) (hz : u (↑(0:K))=↑(0:L))
    (ho : u (↑(1:K))=↑(1:L)) (hu : mapsPencil E F u ∞) (hv : mapsPencil G H u (↑(0:K))) :
    ∃ S : Subfield L,∀ x : L,x∈S ↔ x∈affineImage u := by
  classical
  let a := reciprocalChart (0:K)
  let b := reciprocalChart (0:L)
  let v := changeCharts a u b
  have az : a • (↑(0:K) : OnePoint K)=∞ := chart_pole 0
  have ai : a • (∞ : OnePoint K)=↑(0:K) := chart_infty 0
  have bz : b • (↑(0:L) : OnePoint L)=∞ := chart_pole 0
  have bi : b • (∞ : OnePoint L)=↑(0:L) := chart_infty 0
  have vi : v ∞=∞ := by change b • u (a • ∞)=∞; rw [ai,hz,bz]
  have vz : v (↑(0:K))=↑(0:L) := by change b • u (a • (↑(0:K) : OnePoint K))=_; rw [az,hi,bi]
  have vp : mapsPencil G H v ∞ := maps_changeCharts G H a u b ∞ (ai.symm ▸ hv)
  let A := secantAddGroup F (affineImage u) ⟨↑(0:K),hz⟩ (full_pencil_secants E F hi hu) c c0 c1
  let B := secantAddGroup H (affineImage v) ⟨↑(0:K),vz⟩ (full_pencil_secants G H vi vp) d d0 d1
  have inverse (x : L) : x∈A ↔ x⁻¹∈B := by
    by_cases h : x=0
    · simp [h]
    have bx : b • (↑x : OnePoint L)=↑(x⁻¹) := by
      simpa only [b,sub_zero,one_div] using chart_finite (t:=(0:L)) (x:=x) h
    exact (bx ▸ range_changeCharts a u b (↑x : OnePoint L)).symm
  obtain ⟨S,hS,_⟩ := reciprocal_subfield A B (show (1:L)∈affineImage u from ⟨↑(1:K),ho⟩)
    (fun x hx ↦ (inverse x).mp hx) (fun x hx ↦ (inverse x⁻¹).mpr (by simpa only [inv_inv] using hx))
  exact ⟨S,fun x ↦ by change x∈S.toAddSubgroup ↔ x∈A; rw [hS]⟩

#print axioms normalized_range_subfield
end Erdos722.SublineEmbeddings
