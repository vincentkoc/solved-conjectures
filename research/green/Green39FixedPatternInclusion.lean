import Green39IndependentSliceProbability
import Green39BinomialAvoidance

/-! # Probability that a fixed pattern is contained in a uniform sample -/

open Finset Green39IndependentSliceProbability Green39SliceExtensions Green39BinomialAvoidance
open scoped Classical

namespace Green39FixedPatternInclusion

variable {G : Type*} [Fintype G]

theorem pattern_prob (D : Finset G) {k : ℕ} (fit : k ≤ Fintype.card G)
    (pos : 0<Fintype.card G) (size : D.card ≤ k) :
    chance (fun A => D⊆A) k ≤ ((k:ℝ)/Fintype.card G)^D.card := by
  classical
  let N := Fintype.card G
  let j := D.card
  have count : (good (fun A => D⊆A) k).card ≤ (N-j).choose (k-j) := by
    have maps (A : Finset G) (ha : A∈good (fun A => D⊆A) k) : A\D ∈ Dᶜ.powersetCard (k-j) := by
      obtain ⟨sz,sub⟩ := mem_good.mp ha
      exact mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,by rw [card_sdiff_of_subset sub,sz]⟩
    have inj (A : Finset G) (ha : A∈good (fun A => D⊆A) k) (B : Finset G)
        (hb : B∈good (fun A => D⊆A) k) (eq : A\D=B\D) : A=B := by
      have h := congrArg (fun U : Finset G => U∪D) eq
      simpa only [sdiff_union_of_subset (mem_good.mp ha).2,sdiff_union_of_subset (mem_good.mp hb).2] using h
    calc
      _ ≤ (Dᶜ.powersetCard (k-j)).card := card_le_card_of_injOn (s:=good (fun A => D⊆A) k) (fun A => A\D)
        (fun _ ha => maps _ ha) (fun _ ha _ hb eq => inj _ ha _ hb eq)
      _ = _ := by simp [N,j,card_compl]
  have kj : j≤N := size.trans fit
  have den : 0<(N.choose k:ℝ) := by exact_mod_cast Nat.choose_pos fit
  have den' : 0<(N.choose j:ℝ) := by exact_mod_cast Nat.choose_pos kj
  have nn : 0<(N:ℝ) := by exact_mod_cast pos
  have ident : (N.choose k:ℝ)*(k.choose j:ℝ)=(N.choose j:ℝ)*((N-j).choose (k-j):ℝ) := by
    exact_mod_cast Nat.choose_mul (n:=N) size
  have cross : (k.choose j:ℝ)*(N:ℝ)^j ≤ (N.choose j:ℝ)*(k:ℝ)^j := by exact_mod_cast choose_cross k N j fit
  calc
    _ ≤ ((N-j).choose (k-j):ℝ)/(N.choose k:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast count) den.le
    _ = (k.choose j:ℝ)/(N.choose j:ℝ) := (div_eq_div_iff den.ne' den'.ne').mpr (by linarith only [ident])
    _ ≤ _ := by rw [div_pow];apply (div_le_div_iff₀ den' (pow_pos nn _)).mpr;linarith only [cross]

#print axioms pattern_prob

end Green39FixedPatternInclusion
