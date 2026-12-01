import Erdos722PointedOvoidComparison
import Erdos722PointedDesignProduct

/-! Label the two classical circle designs on any common ground set,
with the shared point pencil at any prescribed label. -/
namespace Erdos722.OvoidSections
open Finset
open scoped Classical
noncomputable section
variable {K V : Type*} [Field K] [Fintype K] [CharP K 2] [DecidableEq V]

def onLabels (N : K → K → K) (e : Label K ≃ V) : Finset (Finset V) :=
  (design N).map e.finsetCongr.toEmbedding

theorem labelled_pair (m : ℕ) (hm : 0 < m) (ord : Fintype.card K=2^(2*m+1)) (e : Label K ≃ V) :
    let q := Fintype.card K
    let D := onLabels classicalNorm e
    let T := onLabels (titsNorm (iterateFrobenius K 2 (m+1))) e
    D.IsBlockDesign 3 (q+1) ∧ T.IsBlockDesign 3 (q+1) ∧
    (D∩T).card=q*(q+1) ∧ (∀ B,B∈D ∧ B∈T ↔ B∈D ∧ e none∈B) ∧
    ∀ B∈D,∀ C∈T,e none∉B → e none∉C → (B∩C).card≤2*2^(m+1)+4 := by
  classical
  let θ := iterateFrobenius K 2 (m+1)
  let E := design (classicalNorm (K:=K))
  let F := design (titsNorm θ)
  have lift (N : K → K → K) (h : (design N).IsBlockDesign 3 (Fintype.card K+1)) :
      (onLabels N e).IsBlockDesign 3 (Fintype.card K+1) := by
    rw [onLabels,map_eq_image]
    exact PointedProduct.relabel_design e h
  have sq := tits_field_power m ord
  refine ⟨lift _ (companion_design θ sq),lift _ (suzuki_design θ sq),?_,?_,?_⟩
  · change (E.map e.finsetCongr.toEmbedding ∩ F.map e.finsetCongr.toEmbedding).card=_
    rw [←map_inter,card_map]
    exact common_star_count m hm ord
  · intro B
    obtain ⟨b,rfl⟩ := e.finsetCongr.surjective B
    change e.finsetCongr b∈E.map e.finsetCongr.toEmbedding ∧ e.finsetCongr b∈F.map e.finsetCongr.toEmbedding ↔
      e.finsetCongr b∈E.map e.finsetCongr.toEmbedding ∧ e none∈e.finsetCongr b
    have pt : e none∈e.finsetCongr b ↔ none∈b := by simp [Equiv.finsetCongr_apply]
    rw [pt]
    simpa only [mem_map_equiv,Equiv.symm_apply_apply] using common_circle_iff m hm ord b
  · rintro B hb C hc bf cf
    obtain ⟨A,ha,rfl⟩ := mem_map.mp hb
    obtain ⟨J,hj,rfl⟩ := mem_map.mp hc
    have ma : circle classicalNorm A := (mem_filter.mp ha).2
    have mj : circle (titsNorm θ) J := (mem_filter.mp hj).2
    have af : none∉A := fun h ↦ bf (mem_map_of_mem e.toEmbedding h)
    have jf : none∉J := fun h ↦ cf (mem_map_of_mem e.toEmbedding h)
    change (A.map e.toEmbedding ∩ J.map e.toEmbedding).card≤_
    rw [←map_inter,card_map]
    exact ordinary_intersection (m+1) ma mj af jf

theorem suzuki_companions (m : ℕ) (hm : 0 < m) :
    let q := 2^(2*m+1)
    ∀ z : Fin (q^2+1),∃ D T : Finset (Finset (Fin (q^2+1))),
      D.IsBlockDesign 3 (q+1) ∧ T.IsBlockDesign 3 (q+1) ∧ D≠T ∧
      D.card=q*(q^2+1) ∧ T.card=q*(q^2+1) ∧ (D∩T).card=q*(q+1) ∧ (∀ B,B∈D ∧ B∈T ↔ B∈D ∧ z∈B) ∧
      ∀ B∈D,∀ C∈T,z∉B → z∉C → (B∩C).card≤2*2^(m+1)+4 := by
  classical
  let K := GaloisField 2 (2*m+1)
  let : Fintype K := Fintype.ofFinite K
  let q := 2^(2*m+1)
  have ord : Fintype.card K=q := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card 2 _ (by omega)
  have size : Fintype.card (Label K)=q^2+1 := by simp [Label,ord,pow_two]
  let f := Fintype.equivFinOfCardEq size
  dsimp only
  intro z
  let e := f.trans (Equiv.swap (f none) z)
  have ez : e none=z := by simp [e]
  refine ⟨onLabels classicalNorm e,onLabels (titsNorm (iterateFrobenius K 2 (m+1))) e,?_⟩
  have pair := labelled_pair m hm ord e
  dsimp only at pair
  rw [ord,ez] at pair
  obtain ⟨d,t,shared,exactly,overlap⟩ := pair
  have qpos : 1<q := Nat.one_lt_pow (by omega) (by decide)
  have qsize : Fintype.card (Fin (q^2+1))=q^2+1 := Fintype.card_fin _
  have cd := OffPencil.quadratic_design_counts qpos qsize _ d z
  have ct := OffPencil.quadratic_design_counts qpos qsize _ t z
  refine ⟨d,t,?_,cd.1,ct.1,shared,exactly,overlap⟩
  intro eq
  have positive : 0<q^2*(q-1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  obtain ⟨B,hB⟩ := card_pos.mp (cd.2.2.symm ▸ positive)
  obtain ⟨inD,miss⟩ := mem_filter.mp hB
  exact miss ((exactly B).mp ⟨inD,eq ▸ inD⟩).2

#print axioms onLabels
#print axioms labelled_pair
#print axioms suzuki_companions
end
end Erdos722.OvoidSections
