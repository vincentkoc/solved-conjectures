import Green21DyadicGroupedEquation
import Green21LiteralDyadicDepth
import Green21ResidueOrderDigits

/-! # Milićević's conclusion at bounded cancellation depth -/

namespace Green21ControlledDyadicEquation

open Finset Green21ExactDyadicOrder Green21DyadicForbiddenGaps Green21DyadicSubsetProfile
open Green21ResidueOrderDigits

theorem colour_profile {k r L : ℕ} (a : Fin k → ℤ) (ha : Controlled a L) :
    ∃ col : ZMod (2^r) → Fin ((differences (orders a)).card+1) × ZMod (2^L),
      ∀ x : Fin k → ZMod (2^r), (∀ i j, col (x i)=col (x j)) →
      ∑ i,(a i : ZMod (2^r))*x i=0 →
      ∀ i,2^(r-Green21.maxDepth (r := r) (fun j => (a j : ZMod (2^r)))) ∣ (x i).val := by
  classical
  obtain ⟨c,hc⟩ := separate (orders a) r
  let col := fun x : ZMod (2^r) => (c (ord (x.val:ℤ)),digit (L := L) (oddUnit x.val))
  refine ⟨col,?_⟩
  intro x mono eq i
  let I := univ.filter fun j => (x j).val≠0
  let v := fun j => ord ((x j).val:ℤ)
  let u := fun j => oddUnit ((x j).val:ℤ)
  by_cases hi : (x i).val=0
  · simp [hi]
  have hiI : i∈I := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hx : ∀ j∈I, ((x j).val:ℤ)=(2:ℤ)^(v j)*u j := by
    intro j hj
    exact factor (by exact_mod_cast (mem_filter.mp hj).2)
  have whole : (2:ℤ)^r ∣ ∑ j,a j*((x j).val:ℤ) := by
    have zero : ((∑ j,a j*((x j).val:ℤ) : ℤ) : ZMod (2^r))=0 := by simpa using eq
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have support : ∑ j∈I,a j*((x j).val:ℤ) = ∑ j,a j*((x j).val:ℤ) := by
    apply sum_subset (subset_univ I)
    intro j _ h
    have zero : (x j).val=0 := by simpa [I] using h
    simp [zero]
  have sum : (2:ℤ)^r ∣ ∑ j∈I,a j*(2^v j*u j) := by
    rw [←support] at whole
    convert whole using 1
    apply sum_congr rfl
    intro j hj
    rw [←hx j hj]
  have gp := Green21DyadicGroupedEquation.groups a ha I v u (u i) (odd _) (by
    intro j _
    exact agree (congrArg Prod.snd (mono j i))) (by
      intro j hj b hb s hs t ht e
      exact hc _ _ s t (level_lt _ (mem_filter.mp hj).2) (level_lt _ (mem_filter.mp hb).2)
        hs ht (congrArg Prod.fst (mono j b)) e) sum
  obtain ⟨J,hJ,h⟩ := gp i hiI
  have dep := Green21LiteralDyadicDepth.min_order (r := r) a J ⟨i,hJ⟩
  have dv : (2:ℤ)^(r-Green21.maxDepth (r := r) (fun j => (a j : ZMod (2^r)))) ∣ ((x i).val:ℤ) :=
    divides.mpr (Or.inr (by change _ ≤ v i; omega))
  exact_mod_cast dv

theorem uniform {k r L : ℕ} (a : Fin k → ℤ) (ha : Controlled a L) :
    ∃ col : ZMod (2^r) → Fin (((2^k)^2+1)*2^L),
      ∀ x : Fin k → ZMod (2^r), (∀ i j, col (x i)=col (x j)) →
      ∑ i,(a i : ZMod (2^r))*x i=0 →
      ∀ i,2^(r-Green21.maxDepth (r := r) (fun j => (a j : ZMod (2^r)))) ∣ (x i).val := by
  classical
  obtain ⟨c,hc⟩ := colour_profile a ha
  let A := Fin ((differences (orders a)).card+1) × ZMod (2^L)
  have small : (differences (orders a)).card ≤ (2^k)^2 :=
    (card_differences _).trans (Nat.pow_le_pow_left (card_orders a) 2)
  have card : Fintype.card A ≤ ((2^k)^2+1)*2^L := by
    simpa [A] using Nat.mul_le_mul_right (2^L) (Nat.succ_le_succ small)
  let f := (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb card)
  exact ⟨fun x => f (c x),fun x h => hc x (fun i j => f.injective (h i j))⟩

end Green21ControlledDyadicEquation

#print axioms Green21ControlledDyadicEquation.uniform
