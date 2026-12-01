import Erdos510CosineGridFrequencies
import Erdos510PairedWordFibres

/-! The even signed relation count contains every ordering of both signs
of each of the members of an r-element support. Additional coincidences
between integer frequencies can increase the count. -/

open Finset Erdos510CosineGridFrequencies Erdos510PairedWordFibres

namespace Erdos510PairedMomentBound

variable {ι : Type*} [Fintype ι]

noncomputable def elementary (w : ι → ℝ) (r : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset ι).powersetCard r, ∏ i ∈ s,(w i)^2

theorem paired_lower (a : ι → ℕ) (w : ι → ℝ) (hw : ∀ i,0≤w i) (r : ℕ) :
    ((2*r).factorial:ℝ)*elementary w r ≤ words a w (2*r) := by
  classical
  let D := Σ s : Supports ι r, Fin (2*r) ≃ ↥s.val × Bool
  let f := packed (ι:=ι) (r:=r)
  let cost (v : Fin (2*r) → ι × Bool) : ℝ :=
    if (∑ j,signed a (v j))=0 then ∏ j,w (v j).1 else 0
  have good (u : D) : cost (f u)=∏ i ∈ u.1.val,(w i)^2 := by
    obtain ⟨s,e⟩ := u
    have eq := balanced s e (fun i => (a i:ℤ))
    change (∑ j,signed a (code s e j))=0 at eq
    change (if (∑ j,signed a (code s e j))=0 then ∏ j,w (code s e j).1 else 0)=_
    rw [if_pos eq,weight]
  have total : (∑ u : D,cost (f u))=((2*r).factorial:ℝ)*elementary w r := by
    simp_rw [good]
    rw [Fintype.sum_sigma]
    simp only [sum_const,card_univ,nsmul_eq_mul,count,← mul_sum]
    exact congrArg (fun z : ℝ => ((2*r).factorial:ℝ)*z) (Finset.sum_coe_sort (univ.powersetCard r) (fun s : Finset ι => ∏ i ∈ s,(w i)^2))
  have image_eq : ∑ v ∈ univ.image f,cost v = ∑ u : D,cost (f u) := sum_image (packed_injective r).injOn
  rw [← total,← image_eq]
  change ∑ v ∈ univ.image f,cost v ≤ ∑ v,cost v
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro v _ _
  dsimp only [cost]
  split <;> first | exact prod_nonneg (fun i _ => hw _) | exact le_rfl

theorem elementary_one (r : ℕ) :
    elementary (fun _ : ι => 1) r=((Fintype.card ι).choose r:ℝ) := by
  simp [elementary]

end Erdos510PairedMomentBound
