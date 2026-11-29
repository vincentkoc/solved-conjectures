import ThetaPrimeUnitNeighborhoods
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Factorial cylinders times real continuity sets determine a probability law on the product. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Arxiv.«2501.03234».ThetaUnitRealRectangles
open ThetaPrimeUnitNeighborhoods ThetaProfiniteUnits

def cell (n : ℕ) (x : G) := {z | address z n=address x n}
lemma cell_open (n : ℕ) (x : G) : IsOpen (cell n x) := by
  have e : cell n x=projection n ⁻¹' {projection n x} := by
    ext z
    change address z n=address x n ↔ projection n z=projection n x
    exact ⟨refines le_rfl,fun h => congrArg (fun u : U n => (u : ZMod n.factorial).val) h⟩
  rw [e]
  exact (isOpen_discrete _).preimage (continuous_projection n)

lemma nested {a b : G} {i j : ℕ} (hij : i≤j) {z : G} (za : z∈cell i a) (zb : z∈cell j b) :
    cell j b ⊆ cell i a := by
  intro x hx
  change address x i=address a i
  rw [← za,← ThetaPrimeUnitNeighborhoods.compatible x hij,← ThetaPrimeUnitNeighborhoods.compatible z hij]
  change address x j=address b j at hx
  change address z j=address b j at zb
  rw [hx,zb]

def boxes : Set (Set (G×ℝ)) := {W | ∃ n x E, MeasurableSet E ∧ (frontier E).Countable ∧ W=cell n x ×ˢ E}

lemma measurable {W : Set (G×ℝ)} (h : W∈boxes) : MeasurableSet W := by
  obtain ⟨n,x,E,he,_,rfl⟩ := h
  exact (cell_open n x).measurableSet.prod he

lemma box_inter {n m : ℕ} {x y : G} {E V : Set ℝ} (hn : n ≤ m) (h :
    ((cell n x ×ˢ E) ∩ (cell m y ×ˢ V)).Nonempty) :
    (cell n x ×ˢ E) ∩ (cell m y ×ˢ V)=cell m y ×ˢ (E∩V) := by
  obtain ⟨⟨z,t⟩,hz⟩ := h
  have sub := nested hn hz.1.1 hz.2.1
  ext p
  change (p.1∈cell n x ∧ p.2∈E) ∧ (p.1∈cell m y ∧ p.2∈V) ↔ p.1∈cell m y ∧ p.2∈E ∧ p.2∈V
  constructor
  · rintro ⟨⟨_,a⟩,b,c⟩;exact ⟨b,a,c⟩
  · rintro ⟨a,b,c⟩;exact ⟨⟨sub a,b⟩,a,c⟩

theorem pi_system : IsPiSystem boxes := by
  intro A hA B hB h
  obtain ⟨n,x,E,he,ce,rfl⟩ := hA
  obtain ⟨m,y,V,hv,cv,rfl⟩ := hB
  rcases le_total n m with hn|hm
  · exact ⟨m,y,E∩V,he.inter hv,(ce.union cv).mono ((frontier_inter_subset E V).trans (union_subset_union inter_subset_left inter_subset_right)),box_inter hn h⟩
  · rw [inter_comm] at h ⊢
    exact ⟨n,x,V∩E,hv.inter he,(cv.union ce).mono ((frontier_inter_subset V E).trans (union_subset_union inter_subset_left inter_subset_right)),box_inter hm h⟩

theorem basis {W : Set (G×ℝ)} (h : IsOpen W) {p : G×ℝ} (hp : p∈W) :
    ∃ A∈boxes,A∈𝓝 p ∧ A⊆W := by
  obtain ⟨U,V,ou,ov,hx,hy,huv⟩ := isOpen_prod_iff.mp h p.1 p.2 hp
  obtain ⟨n,hs⟩ := ThetaPrimeUnitNeighborhoods.basis ou hx
  rw [cell_eq] at hs
  obtain ⟨d,hd,hdV⟩ := Metric.isOpen_iff.mp ov p.2 hy
  let I := Ioo (p.2-d) (p.2+d)
  have hI : I=Metric.ball p.2 d := (Real.ball_eq_Ioo ..).symm
  have hc : (frontier I).Countable := by
    rw [show I=Ioo (p.2-d) (p.2+d) from rfl,frontier_Ioo (by linarith : p.2-d<p.2+d)]
    exact (countable_singleton _).insert _
  refine ⟨cell n p.1 ×ˢ I,⟨n,p.1,I,isOpen_Ioo.measurableSet,hc,rfl⟩,
    ((cell_open n p.1).prod isOpen_Ioo).mem_nhds ⟨rfl,?_⟩,?_⟩
  · exact ⟨by linarith,by linarith⟩
  · rw [hI];exact (Set.prod_mono hs hdV).trans huv

#print axioms pi_system
#print axioms basis
end Arxiv.«2501.03234».ThetaUnitRealRectangles
