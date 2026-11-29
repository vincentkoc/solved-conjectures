import Green33CoverCountingDeviation
import Green33CoverCountingCross
import Green33CoverCountingAnchors

/-! The exceptional ambient set and the cost of an actual list of cyclic seed anchors. -/
open Finset Green33TranslateOverlap
open scoped Pointwise
namespace Green33CoverCounting
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def neighbors (A B : Finset G) (x : G) : Finset A := univ.filter fun a => x+a.val∈B

def unseen {t : ℕ} (B : Finset G) (p : Fin t → G) : Finset G :=
  univ.filter fun x => ∀ j,x+p j∉B

omit [Fintype G] in
private theorem neighbors_count (A B : Finset G) (x : G) :
    (neighbors A B x).card = (A.filter fun a => x+a∈B).card := by
  simp only [neighbors,card_filter,univ_eq_attach]
  exact sum_attach A (fun a => if x+a∈B then 1 else 0)

noncomputable def deviationBudget (A : Finset G) : ℝ :=
  (A.card : ℝ)^2+2*A.card-2*Fintype.card G+4*(A+A)ᶜ.card

/-- Finite mixing for the number of anchors from a translate into a chosen test set. -/
theorem neighbor_variance (A B : Finset G) :
    ∑ x, (((neighbors A B x).card : ℝ)-A.card*((B.card : ℝ)/Fintype.card G))^2 ≤
      (Fintype.card G : ℝ)*deviationBudget A := by
  classical
  let β : ℝ := B.card/(Fintype.card G:ℝ)
  let f (x : G) : ℝ := (if x∈B then 1 else 0)-β
  have pos : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have βr : 0≤β ∧ β≤1 := ⟨div_nonneg (by positivity) pos.le,(div_le_one pos).mpr (by exact_mod_cast card_le_univ B)⟩
  have unit (x : G) : |f x|≤1 := by
    by_cases h : x∈B <;> simp only [f,h,ite_true,ite_false] <;> exact abs_le.mpr ⟨by linarith [βr.1,βr.2],by linarith [βr.1,βr.2]⟩
  have center : ∑ x,f x=0 := by
    simp only [f,sum_sub_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul,mul_one,β]
    field_simp
    ring
  have row (x : G) : ∑ a∈A,f (x+a) = (neighbors A B x).card-A.card*β := by
    rw [neighbors_count]
    simp only [f,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simpa only [row,β,deviationBudget] using near_cover_mixing A f unit center

noncomputable def poor (A B : Finset G) : Finset G :=
  univ.filter fun x => ((neighbors A B x).card:ℝ)<(A.card:ℝ)/16

/-- If the forbidden sumset occupies at least one eighth of the group, only
a controlled proportion of ambient points have fewer than one sixteenth of the anchors. -/
theorem poor_fraction (A B : Finset G) (apos : 0<A.card)
    (dense : 1/8≤(B.card:ℝ)/Fintype.card G) :
    ((poor A B).card:ℝ)/(Fintype.card G:ℝ) ≤ 256*deviationBudget A/(A.card:ℝ)^2 := by
  classical
  let k : ℝ := A.card
  let μ : ℝ := k*((B.card:ℝ)/Fintype.card G)
  let v (x : G) := (((neighbors A B x).card:ℝ)-μ)^2
  have nonneg (x : G) : 0≤v x := sq_nonneg _
  have kp : 0<k := by dsimp [k]; exact_mod_cast apos
  have low (x : G) (hx : x∈poor A B) : (k/16)^2 ≤ v x := by
    have bad : ((neighbors A B x).card:ℝ)<k/16 := (mem_filter.mp hx).2
    have lead := mul_le_mul_of_nonneg_left dense kp.le
    have d : k/16 ≤ μ - (neighbors A B x).card := by dsimp only [μ]; linarith
    simpa only [v,sub_sq_comm μ] using pow_le_pow_left₀ (by positivity) d 2
  have h := (sum_le_sum low).trans (sum_le_univ_sum_of_nonneg fun x => nonneg x)
  have bd := h.trans (neighbor_variance A B)
  simp only [sum_const,nsmul_eq_mul] at bd
  have np : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_div_iff₀ np (sq_pos_of_pos kp)).mpr
  change _*k^2 ≤ _
  linarith only [show ((poor A B).card:ℝ)*(k/16)^2 ≤ (Fintype.card G:ℝ)*deviationBudget A from bd]

omit [Fintype G] in
private theorem residual_neighbors {A S : Finset G} (inc : S⊆A) :
    ∑ x ∈ A\S, (neighbors A (S+S) x).card ≤ 2*sumExcess A := by
  have eq : (∑ x∈A\S,(neighbors A (S+S) x).card) = (((A\S)×ˢA).filter (fun p => p.1+p.2∈S+S)).card := by
    simp only [neighbors_count,card_filter,sum_product]
  exact eq.le.trans (contaminated_cross_pairs inc)

/-- The container is specified by the seed and the ambient values of the anchors.
Its size and its leakage into the residual are bounded simultaneously. -/
theorem exists_seed_container {S A : Finset G} (inc : S⊆A) (apos : 0<A.card)
    (dense : 1/8≤((S+S).card:ℝ)/Fintype.card G) (t : ℕ) :
    ∃ p : Fin t → G, (∀ j,p j∈A) ∧
      ((unseen (S+S) p).card:ℝ)/Fintype.card G +
      (((A\S)\unseen (S+S) p).card:ℝ)/A.card ≤
      256*deviationBudget A/(A.card:ℝ)^2 + (15/16:ℝ)^t + 2*t*sumExcess A/(A.card:ℝ)^2 := by
  classical
  let : Nonempty A := Finset.Nonempty.to_subtype (card_pos.mp apos)
  let B := S+S
  let H := neighbors A B
  have freq (x : G) (hx : x∉poor A B) : 1/16 ≤ (H x).card/(Fintype.card A:ℝ) := by
    have h : (A.card:ℝ)/16 ≤ (H x).card := le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [Fintype.card_coe,le_div_iff₀ (by exact_mod_cast apos)]
    linarith
  obtain ⟨p,bound⟩ := anchor_selection H (A\S) (poor A B) (1/16) (by norm_num) freq t
  let q (j : Fin t) : G := p j
  have eq : untouched t H p=unseen B q := by ext x; simp [untouched,unseen,H,neighbors,q]
  refine ⟨q,fun j => (p j).property,?_⟩
  rw [eq,Fintype.card_coe] at bound
  have cross : ∑ x∈A\S,((H x).card:ℝ) ≤ 2*(sumExcess A:ℝ) := by exact_mod_cast residual_neighbors inc
  have m := mul_le_mul_of_nonneg_left cross (Nat.cast_nonneg t (α:=ℝ))
  norm_num only at bound
  exact bound.trans (add_le_add (add_le_add (poor_fraction A B apos dense) (le_refl _)) (by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [mul_left_comm,mul_assoc] using m))

#print axioms neighbor_variance
#print axioms poor_fraction
#print axioms exists_seed_container
end Green33CoverCounting
