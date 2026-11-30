import Green39AnchoredGapCounts

/-! # Upper tail for the longest cyclic gap on a fixed-size slice -/

open Finset Real Green39CatalogueTails Green39CyclicGaps Green39AnchoredGapCounts
open Green39SliceExtensions Green39IndependentSliceProbability Green39BinomialAvoidance
open scoped Classical Pointwise

namespace Green39CyclicGapTail

theorem finite_gap_tail {n k m : ℕ} (np : 0<n) (mk : m≤n) (kn : k≤n) :
    chance (fun A : Finset (ZMod (n+1)) => A+interval (n+1) m ≠ univ) (k+1) ≤
      ((k:ℝ)+1)*exp (-(m:ℝ)*k/n) := by
  classical
  let F := fun A : Finset (ZMod (n+1)) => A+interval (n+1) m ≠ univ
  let V := fun A : Finset (ZMod (n+1)) => ∃ a ∈ (univ : Finset (ZMod (n+1))), gap a m A
  have sub : good F (k+1) ⊆ good V (k+1) := by
    intro A ha
    obtain ⟨sz,miss⟩ := mem_good.mp ha
    obtain ⟨a,ha,g⟩ := occupied_gap A (card_pos.mp (by omega)) miss
    exact mem_good.mpr ⟨sz,a,mem_univ a,ha,g⟩
  have mono : chance F (k+1) ≤ chance V (k+1) := by
    unfold chance
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card sub
  let D := ((n+1).choose (k+1):ℝ)
  let H := ((n-m).choose k:ℝ)
  let C := (n.choose k:ℝ)
  have dp : 0<D := by dsimp [D];exact_mod_cast Nat.choose_pos (Nat.succ_le_succ kn)
  have cp : 0<C := by dsimp [C];exact_mod_cast Nat.choose_pos kn
  have ident : ((n:ℝ)+1)*C=D*(k+1) := by
    dsimp [C,D];exact_mod_cast Nat.add_one_mul_choose_eq n k
  have each (a : ZMod (n+1)) : chance (gap a m) (k+1) ≤ H/D := by
    unfold chance
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ dp.le
    have h := gap_count (p:=n+1) (k:=k) a (m:=m) (by omega)
    dsimp [H]
    exact_mod_cast (show (good (gap a m) (k+1)).card≤ (n-m).choose k by simpa using h)
  have frac : H/C ≤ exp (-(m:ℝ)*k/n) := by
    have h := avoid_exp (m:=n-m) np kn (Nat.sub_le n m)
    simpa [H,C,Nat.cast_sub mk] using h
  calc
    _ ≤ chance V (k+1) := mono
    _ ≤ ∑ a : ZMod (n+1), chance (gap a m) (k+1) := chance_catalogue univ _ _
    _ ≤ ∑ _a : ZMod (n+1), H/D := sum_le_sum fun a _ => each a
    _ = ((n:ℝ)+1)*(H/D) := by simp [ZMod.card]
    _ = ((k:ℝ)+1)*(H/C) := by
      field_simp
      nlinarith only [congrArg (fun t : ℝ => H*t) ident]
    _ ≤ _ := mul_le_mul_of_nonneg_left frac (by positivity)

#print axioms finite_gap_tail

end Green39CyclicGapTail
