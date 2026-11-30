import Erdos478PrefixLawReplacement
import Erdos478PerfectRootKernels
import Erdos478CertifiedAlternatingGaps
import Erdos478PoissonScheduleTail
import Erdos478OrderedGapWindows

/-! A horizon-uniform product approximation for a root-count history under
a solvable observation. The simultaneous splitting field may vary with the schedule. -/

namespace Erdos478.JointPoisson
open Polynomial Finset Equiv MulAction FrobeniusCounts StoppedGaps PoissonGaps
  BinaryGap FirstCollision SolvableConditioning
open scoped Classical
noncomputable section

variable (K : Type) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]
variable {B : Type*} [Group B] [Group.IsSolvable B]

theorem conditioned_product (χ : Aut K →* B) (w : B → ℝ) (wn : ∀ b, 0≤w b)
    (f : Schedule) (T : ℕ) (ord : ordered f T) (five : ∀ i<T,5≤(f i).val)
    (full : ∀ i<T, fullGapAction (f i).val)
    (splits : ∀ i<T, ((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    (F : Counts T → ℝ) (hf : ∀ x,0≤F x ∧ F x≤1) :
    |observed (fun g ↦ w (χ g)) (fun i g ↦ fixedGap K (f i).val g) F-
      productMean F*uniform (Aut K) (fun g ↦ w (χ g))| ≤
      (∑ i∈range T,cost ((f i).val-3))*uniform (Aut K) (fun g ↦ w (χ g)) := by
  apply telescope (fun g ↦ w (χ g)) (fun i g ↦ fixedGap K (f i).val g) T (fun i ↦ cost ((f i).val-3)) _ T (le_refl _) F hf
  intro i hi φ unit
  let k := (f i).val
  let s := earlier f i
  have small (j : ℕ) (hj : j∈s) : 0<j ∧ j<k := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact ⟨(f b).prop.pos,ord b i (mem_range.mp hb) hi⟩
  have sp (j : ℕ) (hj : j∈insert k s) : ((rationalGap j).map (algebraMap ℚ K)).Splits := by
    rcases mem_insert.mp hj with rfl|h
    · exact splits i hi
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact splits b (lt_trans (mem_range.mp hb) hi)
  have size := gap_card K (f i).property (splits i hi)
  let N := conditionedKernel K s χ
  have alt : alternatingGroup (GapRoots K k) ≤ N.map (toPermHom (Aut K) (GapRoots K k)) :=
    alternating_image_kernel _ _ χ (by rw [Nat.card_eq_fintype_card,size];exact five i hi)
      (alternating_lower_gaps K s (f i).property (five i hi) (full i hi) small sp)
  let Z (j : ℕ) (g : Aut K) := fixedGap K (f j).val g
  have stable (u : N) (g : Aut K) : countVector Z i (u.val*g) = countVector Z i g := by
    funext j
    exact past_unchanged K f ⟨u.val,u.property.1⟩ g j.val j.isLt
  have hw (u : N) (g : Aut K) : w (χ (u.val*g))=w (χ g) := by
    have hu : χ u.val = 1 := u.property.2
    simp only [map_mul,hu,one_mul]
  have room : k-3+3 ≤ Fintype.card (GapRoots K k) := by
    rw [size]; have := five i hi; change 5≤k at this; omega
  have h := replace_coset N alt (k-3) room (fun g ↦ w (χ g)) (fun g ↦ wn _) hw (countVector Z i) stable
    (fun a b ↦ φ (Fin.snoc a b)) (fun _ _ ↦ unit _)
  have last (g : Aut K) : Fin.snoc (countVector Z i g) (fixedCount (GapRoots K k) g) = countVector Z (i+1) g :=
    countVector_snoc Z i g
  simpa only [last,observed] using h

theorem uniform_product (χ : Aut K →* B) (w : B → ℝ) (wn : ∀ b, 0≤w b)
    (f : Schedule) (T r : ℕ) (ord : ordered f T) (five : ∀ i<T,5≤(f i).val)
    (tail : ∀ i<T,r+3≤(f i).val) (full : ∀ i<T,fullGapAction (f i).val)
    (splits : ∀ i<T,((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    (F : Counts T → ℝ) (hf : ∀ x,0≤F x ∧ F x≤1) :
    |observed (fun g ↦ w (χ g)) (fun i g ↦ fixedGap K (f i).val g) F-
      productMean F*uniform (Aut K) (fun g ↦ w (χ g))| ≤ horizonCost r*uniform (Aut K) (fun g ↦ w (χ g)) := by
  apply (conditioned_product K χ w wn f T ord five full splits F hf).trans
  apply mul_le_mul_of_nonneg_right _ (uniform_nonneg (fun g ↦ wn _))
  apply schedule_cost (f:=fun i ↦ (f i).val-3) T r (fun i hi ↦ by have := tail i hi; omega)
  intro i hi j hj eq
  have ai := five i (mem_range.mp hi)
  have aj := five j (mem_range.mp hj)
  apply ordered_injective ord (le_refl T) hi hj
  exact Subtype.ext (by dsimp at eq; omega)

#print axioms conditioned_product
#print axioms uniform_product
end
end Erdos478.JointPoisson
