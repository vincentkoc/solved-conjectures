import Green51MarkedPointSamples
import Green51IntegralBernoulliMode
import Mathlib.Data.Finset.Powerset

/-! # Transferring a marked-point event to the uniform fixed-size slice -/

open scoped Pointwise

open Finset
namespace Green51UniformSliceFlatLaw
open scoped Classical
variable {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y]

theorem slice_code_count (c : Y) (s : ℕ) (E : Finset V → Prop) [DecidablePred E] :
    ((univ : Finset (Finset V)).filter (fun B => B.card = s ∧ E B)).card *
      (Fintype.card Y-1)^(Fintype.card V-s) ≤
      ((univ : Finset (V→Y)).filter fun f => E (marked c f)).card := by
  classical
  let S := (univ : Finset (Finset V)).filter (fun B => B.card = s ∧ E B)
  calc _ = ∑ B ∈ S, (Fintype.card Y-1)^(Fintype.card V-s) := by simp [S]
       _ = ∑ B ∈ S, ((univ : Finset (V→Y)).filter fun f => marked c f = B).card := by
         apply sum_congr rfl
         intro B hB
         have sz : B.card = s := ((mem_filter.mp hB).2).1
         rw [exact_fiber_card,sz]
       _ = _ := sum_card_fiberwise_eq_card_filter univ S (marked c)
       _ ≤ _ := card_le_card (by
         intro f hf
         have hh := (mem_filter.mp hf).2
         exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hh).2.2⟩)

theorem uniform_conditioning (c : Y) (s : ℕ) (E : Finset V → Prop) [DecidablePred E]
    (colors : 2 ≤ Fintype.card Y) (mean : Fintype.card V = Fintype.card Y*s) :
    (Fintype.card Y)^(Fintype.card V) *
      (((univ : Finset V).powersetCard s).filter E).card ≤
      (Fintype.card V+1) * (Fintype.card V).choose s *
        ((univ : Finset (V→Y)).filter fun f => E (marked c f)).card := by
  classical
  let R := Fintype.card Y-1
  have succ : R+1 = Fintype.card Y := by dsimp only [R]; omega
  have pos : 0 < R := by dsimp [R]; omega
  have budget := modal_budget (N:=Fintype.card V) (s:=s) (R:=R) (by simpa only [succ] using mean) pos
  rw [succ] at budget
  have exact_sets : ((univ : Finset V).powersetCard s).filter E =
      (univ : Finset (Finset V)).filter (fun B => B.card = s ∧ E B) := by ext B; simp
  have bound := slice_code_count c s E
  rw [←exact_sets] at bound
  calc _ ≤ ((Fintype.card V+1)*layer_weight (Fintype.card V) R s) *
           (((univ : Finset V).powersetCard s).filter E).card :=
             Nat.mul_le_mul_right _ budget
       _ = ((Fintype.card V+1)*(Fintype.card V).choose s) *
           ((((univ : Finset V).powersetCard s).filter E).card * R^(Fintype.card V-s)) := by
             unfold layer_weight;ring
       _ ≤ _ := Nat.mul_le_mul_left _ bound

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.slice_code_count
#print axioms Green51UniformSliceFlatLaw.uniform_conditioning
