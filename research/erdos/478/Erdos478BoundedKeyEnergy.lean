import Erdos478ParallelImageFibres

/-! # An image-loss bound with bounded rational-key multiplicity in each cell -/
namespace Erdos478.WeightedOverlaps
open Finset Real AnchorQuotients
open scoped Classical
noncomputable section
variable {ι κ τ : Type*}

def differentKeys (D : Finset ι) (k : ι → τ) :=
  (D ×ˢ D).filter fun z => k z.1≠k z.2

def chargedPairs (D : Finset ι) (c : ι → κ) (k : ι → τ) :=
  (parallelPairs D c).filter fun z => k z.1≠k z.2

theorem mem_charged {D : Finset ι} {c : ι → κ} {k : ι → τ} {z : ι × ι} :
    z∈chargedPairs D c k ↔ z∈parallelPairs D c ∧ k z.1≠k z.2 := mem_filter

theorem key_excess_square (D : Finset ι) (k : ι → τ) {K : ℕ}
    (cap : ∀ x∈D,(D.filter (fun y => k y=k x)).card≤K) :
    (D.card-K)^2≤(differentKeys D k).card := by
  let P := differentKeys D k
  have maps (z : ι × ι) (mz : z∈P) : z.1∈D := (mem_product.mp (mem_filter.mp mz).1).1
  have degree (x : ι) (mx : x∈D) : D.card-K≤(P.filter (fun z => z.1=x)).card := by
    have split := D.card_filter_add_card_filter_not (fun y => k y=k x)
    have small := cap x mx
    calc D.card-K≤(D.filter (fun y => ¬ k y=k x)).card := by omega
         _≤_ := by
           apply card_le_card_of_injOn (fun y => (x,y))
           · intro y my
             obtain ⟨my,ne⟩ := mem_filter.mp my
             exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mx,my⟩,Ne.symm ne⟩,rfl⟩
           · exact (fun _ _ _ _ eq => congrArg Prod.snd eq)
  calc (D.card-K)^2≤D.card*(D.card-K) := by rw [pow_two];exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
       _=∑ _x∈D,(D.card-K) := by simp
       _≤_ := (sum_le_sum degree).trans_eq (card_eq_sum_card_fiberwise maps).symm

theorem charged_card (D : Finset ι) (C : Finset κ) (c : ι → κ) (k : ι → τ)
    (maps : ∀ x∈D,c x∈C) :
    (chargedPairs D c k).card=∑ s∈C,(differentKeys (D.filter fun x => c x=s) k).card := by
  have inside (z) (m : z∈chargedPairs D c k) : c z.1∈C :=
    maps _ (mem_offDiag.mp (mem_parallelPairs.mp (mem_filter.mp m).1).1).1
  rw [card_eq_sum_card_fiberwise inside]
  apply sum_congr rfl
  intro s _
  congr 1
  ext ⟨x,y⟩
  simp only [chargedPairs,parallelPairs,differentKeys,mem_filter,mem_offDiag,mem_product]
  constructor
  · rintro ⟨⟨⟨⟨hx,hy,_⟩,eq⟩,ne⟩,sx⟩
    exact ⟨⟨⟨hx,sx⟩,⟨hy,eq.symm.trans sx⟩⟩,ne⟩
  · rintro ⟨⟨⟨hx,sx⟩,⟨hy,sy⟩⟩,ne⟩
    exact ⟨⟨⟨⟨hx,hy,fun eq => ne (congrArg k eq)⟩,sx.trans sy.symm⟩,ne⟩,sx⟩

/-- Every cell may retain up to `K` uncharged entries. Beyond that allowance, the
squared excess of the omitted indices is controlled by pairs with different keys. -/
theorem loss_from_charged (D : Finset ι) (C : Finset κ) (c : ι → κ) (k : ι → τ) {K : ℕ}
    (maps : ∀ x∈D,c x∈C)
    (cap : ∀ s∈C,∀ x∈D,c x=s → ((D.filter (fun y => c y=s)).filter (fun y => k y=k x)).card≤K) :
    (D.card:ℝ)≤K*C.card+sqrt (C.card*(chargedPairs D c k).card:ℝ) := by
  let cell (s) := D.filter fun x => c x=s
  let excess (s) : ℝ := ((cell s).card-K:ℕ)
  have each (s : κ) : ((cell s).card:ℝ)≤K+excess s := by
    dsimp only [excess]
    exact_mod_cast (show (cell s).card≤K+((cell s).card-K) by omega)
  have sqe (s : κ) (ms : s∈C) : excess s^2≤((differentKeys (cell s) k).card:ℝ) := by
    have h := key_excess_square (cell s) k (K:=K) (fun x m => cap s ms x (mem_filter.mp m).1 (mem_filter.mp m).2)
    dsimp only [excess]
    exact_mod_cast h
  have sums : (D.card:ℝ)=∑ s∈C,((cell s).card:ℝ) := by exact_mod_cast card_eq_sum_card_fiberwise maps
  have squares : ∑ s∈C,excess s^2≤((chargedPairs D c k).card:ℝ) := by
    rw [charged_card D C c k maps,Nat.cast_sum]
    exact sum_le_sum sqe
  have cs : (∑ s∈C,excess s)^2≤(C.card:ℝ)*(chargedPairs D c k).card :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left squares (Nat.cast_nonneg _))
  rw [sums]
  calc _≤∑ s∈C,((K:ℝ)+excess s) := sum_le_sum fun s _ => each s
       _≤_ := by simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (C.card:ℝ) (K:ℝ)] using
                   add_le_add_right (Real.le_sqrt_of_sq_le cs) ((K:ℝ)*C.card)

#print axioms key_excess_square
#print axioms loss_from_charged
end
end Erdos478.WeightedOverlaps
