import Erdos478DistinctCollisionCharge
import Mathlib.Algebra.Order.Chebyshev

/-! # Image representatives and off-diagonal energy in their finite fibres -/
namespace Erdos478.AnchorQuotients
open Finset Real
open scoped Classical
noncomputable section

/-- Choose one index per image value. Each omitted index has a different representative
in the original finite domain with the same value. -/
theorem lost_indices {ι α : Type*} [DecidableEq α] (P : Finset ι) (f : ι → α) :
    ∃ (D : Finset ι) (rep : ι → ι),D⊆P ∧ D.card+(P.image f).card=P.card ∧
      ∀ z∈D,rep z∈P ∧ rep z≠z ∧ f (rep z)=f z := by
  let Y := P.image f
  let pick (y : Y) := (mem_image.mp y.prop).choose
  have spec (y : Y) : pick y∈P ∧ f (pick y)=y.val := (mem_image.mp y.prop).choose_spec
  have inj : Function.Injective pick := fun x y eq => Subtype.ext ((spec x).2.symm.trans ((congrArg f eq).trans (spec y).2))
  let R := Y.attach.image pick
  have sub : R⊆P := by
    rintro x m
    obtain ⟨y,_,rfl⟩ := mem_image.mp m
    exact (spec y).1
  have rc : R.card=Y.card := by simp [R,card_image_of_injective _ inj]
  let rep (z : ι) := if hm : f z∈Y then pick ⟨f z,hm⟩ else z
  refine ⟨P \ R,rep,sdiff_subset,?_,?_⟩
  · change (P \ R).card+Y.card=_
    rw [card_sdiff_of_subset sub,←rc]
    have := card_le_card sub
    omega
  · intro z mz
    obtain ⟨inside,missing⟩ := mem_sdiff.mp mz
    have atY : f z∈Y := mem_image_of_mem f inside
    let y : Y := ⟨f z,atY⟩
    have atR : pick y∈R := mem_image_of_mem pick (mem_attach ..)
    dsimp only [rep]
    rw [dif_pos atY]
    exact ⟨(spec y).1,fun eq => missing (eq ▸ atR),(spec y).2⟩

def parallelPairs {ι κ : Type*} (D : Finset ι) (c : ι → κ) := D.offDiag.filter (fun z => c z.1=c z.2)

theorem mem_parallelPairs {ι κ : Type*} {D : Finset ι} {c : ι → κ} {z : ι × ι} :
    z∈parallelPairs D c ↔ z∈D.offDiag ∧ c z.1=c z.2 := mem_filter

theorem parallel_card {ι κ : Type*} (D : Finset ι) (C : Finset κ) (c : ι → κ) (maps : ∀ x∈D,c x∈C) :
    (parallelPairs D c).card=∑ s∈C,((D.filter (fun x => c x=s)).offDiag).card := by
  have inside (z) (m : z∈parallelPairs D c) : c z.1∈C := maps _ (mem_offDiag.mp (mem_filter.mp m).1).1
  rw [card_eq_sum_card_fiberwise inside]
  apply sum_congr rfl
  intro s _
  congr 1
  ext ⟨x,y⟩
  simp only [parallelPairs,mem_filter,mem_offDiag]
  constructor
  · rintro ⟨⟨⟨hx,hy,ne⟩,eq⟩,sx⟩
    exact ⟨⟨hx,sx⟩,⟨hy,eq.symm.trans sx⟩,ne⟩
  · rintro ⟨⟨hx,sx⟩,⟨hy,sy⟩,ne⟩
    exact ⟨⟨⟨hx,hy,ne⟩,sx.trans sy.symm⟩,sx⟩

theorem loss_from_pairs {ι κ : Type*} (D : Finset ι) (C : Finset κ) (c : ι → κ) (maps : ∀ x∈D,c x∈C) :
    (D.card:ℝ)≤C.card+sqrt (C.card*(parallelPairs D c).card:ℝ) := by
  let n (s) := (D.filter (fun x => c x=s)).card
  let excess (s) : ℝ := (n s-1:ℕ)
  have each (s : κ) : (n s:ℝ)≤1+excess s := by
    dsimp only [excess]
    exact_mod_cast (show n s≤1+(n s-1) by omega)
  have sqe (s : κ) : excess s^2≤((D.filter (fun x => c x=s)).offDiag.card:ℝ) := by
    rw [offDiag_card,←Nat.mul_sub_one]
    change ((n s-1:ℕ):ℝ)^2≤((n s*(n s-1):ℕ):ℝ)
    exact_mod_cast (show (n s-1)^2≤n s*(n s-1) by
      rw [pow_two];exact Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have sums : (D.card:ℝ)=∑ s∈C,(n s:ℝ) := by exact_mod_cast card_eq_sum_card_fiberwise maps
  have squares : ∑ s∈C,excess s^2≤((parallelPairs D c).card:ℝ) := by
    rw [parallel_card D C c maps,Nat.cast_sum]
    exact sum_le_sum fun s _ => sqe s
  have cs : (∑ s∈C,excess s)^2≤(C.card:ℝ)*(parallelPairs D c).card :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left squares (Nat.cast_nonneg _))
  have cut := (Real.le_sqrt_of_sq_le cs)
  rw [sums]
  calc _≤∑ s∈C,(1+excess s) := sum_le_sum fun s _ => each s
       _≤_ := by simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using add_le_add_right cut (C.card:ℝ)

#print axioms lost_indices
#print axioms parallel_card
#print axioms loss_from_pairs
end
end Erdos478.AnchorQuotients
