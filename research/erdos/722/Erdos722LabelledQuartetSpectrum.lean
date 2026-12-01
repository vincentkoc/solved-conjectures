import Erdos722EllipsePencilMultiplicity
import Erdos722LabelledInversivePackings

/-! On a single labelled ground set and for any prescribed infinity point,
construct distinct classical Steiner designs and give their exact
multiplicity at every fourth point of any affine frame. -/
namespace Erdos722.EllipsePencil
open Finset InversivePacking OvoidSections
open scoped Classical
noncomputable section
variable {K V : Type*} [Field K] [Fintype K] [CharP K 2] [DecidableEq V]

def ContainsFour (F : Frame K) (e : Label K ≃ V) (u v : K) (D : Finset (Finset V)) : Prop :=
  ∃ B∈D,e (some (F.point 0 0))∈B ∧ e (some (F.point 1 0))∈B ∧
    e (some (F.point 0 1))∈B ∧ e (some (F.point u v))∈B

omit [CharP K 2] [DecidableEq V] in
theorem labelled_covers (F : Frame K) (e : Label K ≃ V) (i : Chart K) (u v : K) :
    ContainsFour F e u v (onLabels (graph i) e) ↔ Covers F u v i := by
  have mem (B : Finset (Label K)) (z : Label K) : e z∈e.finsetCongr B ↔ z∈B := by simp [Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨B,hit,h0,h1,h2,h3⟩
    obtain ⟨A,hA,rfl⟩ := mem_map.mp hit
    exact ⟨A,hA,⟨(mem A _).mp h0,(mem A _).mp h1,(mem A _).mp h2⟩,(mem A _).mp h3⟩
  · rintro ⟨B,hB,⟨h0,h1,h2⟩,h3⟩
    exact ⟨e.finsetCongr B,mem_map.mpr ⟨B,hB,rfl⟩,(mem B _).mpr h0,(mem B _).mpr h1,
      (mem B _).mpr h2,(mem B _).mpr h3⟩

theorem chart_injective (m : ℕ) (hm : 0 < m) (ord : Fintype.card K=2^(2*m+1)) :
    Function.Injective (fun i : Chart K ↦ design (graph i)) := by
  intro i j eq
  change design (graph i)=design (graph j) at eq
  let F : Frame K := ⟨0,0,1,0,0,1,by simp⟩
  obtain ⟨B,hB,fr⟩ := F.anchor_exists F.anchor_card (graph_design _ (tits_field_power m ord) i)
  exact distinct_charts m hm ord (F.affine_block _ (by simpa [design] using hB) fr) hB (by rwa [←eq])

omit [DecidableEq V] in
theorem twice_chart_count : 2*Fintype.card (Chart K)=Fintype.card K*(Fintype.card K-1) := by
  classical
  have h := twice_coefficients (K:=K)
  simp only [Chart,Fintype.card_prod,Fintype.card_units,Fintype.card_coe]
  nlinarith only [congrArg (fun z ↦ (Fintype.card K-1)*z) h]

theorem labelled_quartet_spectrum (m : ℕ) (hm : 0 < m) :
    let q := 2^(2*m+1)
    let K := GaloisField 2 (2*m+1)
    let : Fintype K := Fintype.ofFinite K
    ∀ pole : Fin (q^2+1),∃ e : Label K ≃ Fin (q^2+1), e none=pole ∧
      ∃ D : Chart K ↪ Finset (Finset (Fin (q^2+1))),
        Fintype.card (Chart K)=q*(q-1)/2 ∧ (∀ i,(D i).IsBlockDesign 3 (q+1)) ∧
        ∀ (F : Frame K) (u v : K), (u,v)≠(0,0) → (u,v)≠(1,0) → (u,v)≠(0,1) →
          (univ.filter (fun i ↦ ContainsFour F e u v (D i))).card=if Eligible u v then q/2 else 0 := by
  classical
  let K := GaloisField 2 (2*m+1)
  let : Fintype K := Fintype.ofFinite K
  let q := 2^(2*m+1)
  have ord : Fintype.card K=q := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card 2 _ (by omega)
  have size : Fintype.card (Label K)=q^2+1 := by simp [Label,ord,pow_two]
  let f := Fintype.equivFinOfCardEq size
  dsimp only
  intro pole
  let e := f.trans (Equiv.swap (f none) pole)
  let D : Chart K ↪ Finset (Finset (Fin (q^2+1))) :=
    ⟨fun i ↦ onLabels (graph i) e,(map_injective e.finsetCongr.toEmbedding).comp (chart_injective m hm ord)⟩
  refine ⟨e,by simp [e],D,?_,?_,?_⟩
  · change Fintype.card (Chart K)=q*(q-1)/2
    have both := twice_chart_count (K:=K)
    rw [ord] at both
    omega
  · intro i
    have re := PointedProduct.relabel_design e (graph_design _ (tits_field_power m ord) i)
    rw [ord] at re
    change ((design _).map e.finsetCongr.toEmbedding).IsBlockDesign 3 _
    rw [map_eq_image]
    exact re
  · intro F u v h0 h1 h2
    change (univ.filter (fun i ↦ ContainsFour F e u v (onLabels (graph i) e))).card=_
    have ct := exact_quartet_count F _ (tits_field_power m ord) h0 h1 h2
    change (univ.filter (Covers F u v)).card=if Eligible u v then Fintype.card K/2 else 0 at ct
    rw [ord] at ct
    simpa only [labelled_covers] using ct

#print axioms ContainsFour
#print axioms labelled_covers
#print axioms chart_injective
#print axioms labelled_quartet_spectrum
end
end Erdos722.EllipsePencil
