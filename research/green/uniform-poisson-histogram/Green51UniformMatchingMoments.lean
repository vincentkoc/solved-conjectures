import Green51CompletedMatchingEdges
import Green51FiniteIncidenceMoments

/-! # Exact matching factorial moments on each size slice -/

open scoped Pointwise

open Finset Green53BasisHoles Green51UniformSliceSpectrum Green51PopularLayers Green51BalancedOmissions
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise

theorem slice_event_mean {n s : ℕ} (C : Finset (Cube n)→Prop) [DecidablePred C] :
    event_mean (fun A : ↥(Green51UniformSliceSpectrum.slice n s) => C A.val)=
      (((Green51UniformSliceSpectrum.slice n s).filter C).card:ℝ)/((Fintype.card (Cube n)).choose s:ℝ) := by
  classical
  unfold event_mean finite_mean
  rw [Fintype.card_coe,slice_card]
  congr 1
  let q (A : Finset (Cube n)) : ℝ := if C A then 1 else 0
  calc _ = ∑ A : ↥(Green51UniformSliceSpectrum.slice n s), q A.val := by
             apply sum_congr rfl
             intro A _
             by_cases h : C A.val <;> simp [q,h]
       _ = _ := by rw [sum_coe_sort (Green51UniformSliceSpectrum.slice n s) q];simp [q,←sum_filter]

theorem inclusion_fraction {n s : ℕ} (T : Finset (Cube n)) (room : s≤Fintype.card (Cube n)) (small : T.card≤ s) :
    event_mean (fun A : ↥(Green51UniformSliceSpectrum.slice n s) => T⊆A.val)=
      (s.choose T.card:ℝ)/((Fintype.card (Cube n)).choose T.card:ℝ) := by
  rw [slice_event_mean]
  have cnt := card_filter_powersetCard_subset T (univ : Finset (Cube n)) s (subset_univ T) small
  simp only [Green51UniformSliceSpectrum.slice,cnt,card_univ]
  have d₁ : 0<((Fintype.card (Cube n)).choose s:ℝ) := by exact_mod_cast Nat.choose_pos room
  have d₂ : 0<((Fintype.card (Cube n)).choose T.card:ℝ) := by exact_mod_cast Nat.choose_pos (small.trans room)
  rw [div_eq_div_iff (ne_of_gt d₁) (ne_of_gt d₂)]
  exact_mod_cast (by simpa [mul_comm] using (Nat.choose_mul (n:=Fintype.card (Cube n)) small).symm)

theorem edge_moment {I : Type*} [Fintype I] {n s : ℕ} (e : (I×Bool)≃Cube n)
    (room : s≤Fintype.card (Cube n)) (r : ℕ) (small : 2*r≤ s) :
    finite_mean (fun A : ↥(Green51UniformSliceSpectrum.slice n s) => ((completed e A.val).card.choose r:ℝ))=
      ((Fintype.card I).choose r:ℝ)*(s.choose (2*r):ℝ)/((Fintype.card (Cube n)).choose (2*r):ℝ) := by
  classical
  rw [subset_moment (univ : Finset I) (fun A : ↥(Green51UniformSliceSpectrum.slice n s) => completed e A.val) (fun _ => subset_univ _) r]
  have ev (T : Finset I) (mem : T∈(univ : Finset I).powersetCard r) :
      event_mean (fun A : ↥(Green51UniformSliceSpectrum.slice n s) => T⊆completed e A.val)=
        (s.choose (2*r):ℝ)/((Fintype.card (Cube n)).choose (2*r):ℝ) := by
    have sz := (ends_card e T).trans (congrArg (2*·) (mem_powersetCard.mp mem).2)
    have laws : (fun A : ↥(Green51UniformSliceSpectrum.slice n s) => T⊆completed e A.val)=(fun A => ends e T⊆A.val) := by
      funext A;exact propext (chosen_ends e T A.val)
    rw [laws,inclusion_fraction _ room (sz.trans_le small),sz]
  rw [sum_congr rfl ev]
  simp [mul_div_assoc]

theorem direction_moment {n s : ℕ} {a : Cube n} (nz : a≠0) (room : s≤Fintype.card (Cube n))
    (r : ℕ) (small : 2*r≤ s) :
    let N := Fintype.card (Cube n)
    finite_mean (fun A : ↥(Green51UniformSliceSpectrum.slice n s) => (((representatives A.val a).card/2).choose r:ℝ))=
      ((N/2).choose r:ℝ)*(s.choose (2*r):ℝ)/(N.choose (2*r):ℝ) := by
  obtain ⟨R,e,step,sz⟩ := Green51TypicalGraphDoubles.additive_chart nz
  have half : Fintype.card ↥R=Fintype.card (Cube n)/2 := by rw [Fintype.card_coe];omega
  have clean (A : Finset (Cube n)) : (representatives A a).card/2=(completed e A).card := by
    rw [representatives_twice e a step];omega
  dsimp only
  simp_rw [clean]
  rw [edge_moment e room r small,half]

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.slice_event_mean
#print axioms Green51SlicePoissonHistogram.inclusion_fraction
#print axioms Green51SlicePoissonHistogram.edge_moment
#print axioms Green51SlicePoissonHistogram.direction_moment
