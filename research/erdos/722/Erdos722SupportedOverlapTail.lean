import Erdos722SupportedCarrierTargets
import Erdos722OneSidedPermutationTail

/-! Lower deviations from the exact overlap predicted by the supported target blocks. -/
namespace Erdos722.BlockRefinements.Model
open Finset Equiv Real
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

theorem supported_lower_tail {T : Finset (Finset V)} (target : uniqueThrough t T) (km : k≤m)
    (fresh : 0<(m-k-t).choose (k-t)) {s δ : ℝ} (ss : 0≤s)
    (W : Finset M.Word)
    (small : ∀ w∈W,((M.blocks w∩T).card:ℝ)≤(M.pool∩T).card/((m-t).choose (k-t):ℝ)-δ) :
    (W.card:ℝ)≤Fintype.card M.Word*
      exp (-s*δ+s^2*(1+M.pattern.card/((m-k-t).choose (k-t):ℝ))*
        ((M.pool∩T).card/((m-t).choose (k-t):ℝ))) := by
  classical
  let G := Perm (Fin m)
  let C := ((m-t).choose (k-t):ℝ)
  let P := ((m-k-t).choose (k-t):ℝ)
  let K := 1+(M.pattern.card:ℝ)/P
  let f (j : M.master) (g : G) : ℝ := (M.scored M.pattern T j g).card
  let μ (j : M.master) : ℝ := (M.candidates T j).card/C
  have hC : 0<C := by dsimp only [C];exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right km t)
  have hP : 0<P := by dsimp only [P];exact_mod_cast fresh
  have count (j : M.master) : C*(∑ g,f j g)=Fintype.card G*((M.candidates T j).card:ℝ) := by
    dsimp only [C,f]
    simp_rw [M.local_score]
    have nat := overlap_first M.inner (M.candidates_uniform T j) M.order (by simpa using km)
    simp only [Fintype.card_fin] at nat
    dsimp only [G]
    exact_mod_cast nat
  have mean (j : M.master) : (∑ g,f j g)=Fintype.card G*μ j := by
    dsimp only [μ]
    rw [←mul_div_assoc,eq_div_iff hC.ne',mul_comm _ C,count]
  have second (j : M.master) : (∑ g,(f j g)^2)≤K*(Fintype.card G*μ j) := by
    have nat := overlap_second M.inner (M.candidates_unique target j) M.order
    simp only [Fintype.card_fin] at nat
    have cast : P*(∑ g,(f j g)^2)≤(P+M.pattern.card)*(∑ g,f j g) := by
      dsimp only [P,f];simp_rw [M.local_score];exact_mod_cast nat
    rw [←mean,show K=(P+M.pattern.card)/P by dsimp only [K];field_simp]
    rw [div_mul_eq_mul_div,le_div_iff₀ hP,mul_comm _ P]
    exact cast
  have supported : (∑ j,μ j)=(M.pool∩T).card/C := by
    dsimp only [μ];rw [←sum_div,M.supported_count,Nat.cast_sum]
  have score (w : M.Word) : (∑ j,f j (w j))=((M.blocks w∩T).card:ℝ) := by
    dsimp only [f];rw [←Nat.cast_sum];exact congrArg Nat.cast (M.whole_score T w)
  have bound := summed_lower_tail f μ ss (fun _ _ => Nat.cast_nonneg _) mean second W
    (fun w hw => (score w).trans_le ((small w hw).trans_eq (by rw [supported])))
  simpa only [supported] using bound

#print axioms supported_lower_tail
end
end Erdos722.BlockRefinements.Model