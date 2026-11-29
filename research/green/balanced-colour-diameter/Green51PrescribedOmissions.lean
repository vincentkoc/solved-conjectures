import Green51MissingColourDirections
import Green51QuotaOmissionEvents

/-! # Uniform relative bounds for distinct omissions under the exact quota law -/

open scoped Pointwise

open Finset Real Green51PartitionFailure
open scoped Classical Pointwise BigOperators
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V] {L : ℕ}

theorem quota_missing_bounds (f : V → Fin L) (K : ℕ) (kp : 1 ≤ K)
    (size : ∀ i,K ≤ (word_cell f i).card ∧ (word_cell f i).card ≤ K+1)
    (J : Finset (Fin L × V)) (valid : J⊆pair_space V L)
    (scale : 2*(3*J.card+1)*(K+1) ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    let s : ℝ := J.card
    let a := (K:ℝ)^2/(2*N)
    let E := s*balanced_error N K s
    let Q := quota_frequency f (fun w => J⊆missing_pairs w)
    exp (-s*a-E) ≤ Q ∧ Q ≤ exp (-s*a+E) := by
  classical
  intro N s a E Q
  let I := J.image Prod.fst
  let T := directions J
  let C := word_cell f
  have sep (i : Fin L) (_hi : i∈I) (j : Fin L) (_hj : j∈I) (ne : i≠j) : Disjoint (C i) (C j) := by
    apply disjoint_left.mpr
    exact fun x hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have nz (i : Fin L) (_hi : i∈I) : 0∉T i := by
    intro h
    have mem := valid ((mem_directions J i 0).mp h)
    simpa [pair_space] using mem
  have width (i : Fin L) (_hi : i∈I) : (T i).card ≤ J.card := by
    rw [direction_card]
    exact card_le_card (filter_subset ..)
  have len : I.card ≤ J.card := card_image_le
  have mass : (∑ i∈I,((T i).card:ℝ))=s := by dsimp only [s,I,T];exact_mod_cast direction_mass J
  let P := fun i (B : Finset V) => Disjoint (B+B) (T i)
  have law : event_mean (observed C P I)=Q := by
    calc _ = quota_frequency f (fun w => ∀ i∈I,P i (word_cell w i)) :=
           image_word_law f (fun D => ∀ i∈I,P i (D i))
         _ = Q := by
           unfold Q
           congr 1
           funext w
           exact propext (all_missing J valid w)
  have raw := joint_missing_bounds I C T K J.card kp (fun i _ => size i) sep nz width len scale
  change exp (-(∑ i∈I,((T i).card:ℝ))*a-I.card*balanced_error N K s) ≤ event_mean (observed C P I) ∧
    event_mean (observed C P I) ≤ exp (-(∑ i∈I,((T i).card:ℝ))*a+I.card*balanced_error N K s) at raw
  rw [mass,law] at raw
  have epos : 0 ≤ balanced_error N K s := by dsimp [balanced_error,N,s]; positivity
  have es : (I.card:ℝ)*balanced_error N K s ≤ E := by
    exact mul_le_mul_of_nonneg_right (by dsimp only [s];exact_mod_cast len) epos
  exact ⟨(exp_le_exp.mpr (sub_le_sub_left es _)).trans raw.1,
    raw.2.trans (exp_le_exp.mpr (add_le_add_right es _))⟩

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.quota_missing_bounds
