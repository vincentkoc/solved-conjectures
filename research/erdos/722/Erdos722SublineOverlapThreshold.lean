import Erdos722SublineRefinementModels
import Erdos722CriticalRefinementFamilies

/-! # Distance-separated ordinary Steiner designs on the projective subline orders -/
namespace Erdos722.BlockRefinements
open Finset Filter Real Erdos722.RefinementPacking
open scoped Topology
noncomputable section

private theorem orders_top {q : ℕ} (big : 1<q) : Tendsto (fun d : ℕ => q^d+1) atTop atTop :=
  tendsto_atTop_mono (fun d => (Nat.lt_pow_self (n:=d) big).le.trans (Nat.le_succ _)) tendsto_id

/-- Every sufficiently large tower degree supplies an actual master and an exponential packing on its points. -/
theorem subline_tower_packing (p a e : ℕ) [Fact p.Prime] (ha : 0<a) (he : 0<e)
    {θ : ℝ} (above : threshold 3 (p^a+1) ((p^a)^e+1)<θ) (one : θ≤1) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ d : ℕ in atTop,
      ∃ M : Model (Fin (((p^a)^e)^d+1)) 3 (p^a+1) ((p^a)^e+1),
      ∃ F,M.Separated θ F ∧ exp (c*M.master.card)≤F.card := by
  have q := Nat.one_lt_pow ha.ne' (Fact.out : p.Prime).one_lt
  have km : p^a+1≤(p^a)^e+1 := Nat.succ_le_succ (le_self_pow₀ q.le he.ne')
  obtain ⟨c,cp,pack⟩ := exponential_families 3 _ _ (by decide) km above one
  refine ⟨c,cp,?_⟩
  filter_upwards [(orders_top (Nat.one_lt_pow he.ne' q)).eventually pack,eventually_gt_atTop 0] with d h hd
  obtain ⟨M⟩ := subline_model p a e d ha he hd q
  exact ⟨M,h M⟩

/-- On 16^d+1 points the sharp threshold is 1/91. The separation bound here uses the full point permutation group. -/
theorem five_point_packing {θ : ℝ} (above : 1/91<θ) (one : θ≤1) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ d : ℕ in atTop,∃ F : Finset (Finset (Finset (Fin (16^d+1)))),
      (∀ H∈F,H.IsBlockDesign 3 5) ∧
      (∀ H∈F,∀ K∈F,H≠K → ∀ g : Equiv.Perm (Fin (16^d+1)),
        ((H∩relabel g K).card:ℝ) < θ*((16^d+1).choose 3:ℕ)/10) ∧
      exp (c*((16^d+1).choose 3:ℕ))≤F.card := by
  have cut : threshold 3 5 17=(1:ℝ)/91 := by norm_num [threshold,Nat.choose]
  obtain ⟨s,sp,pack⟩ := exponential_families 3 5 17 (by decide) (by decide) (cut ▸ above) one
  refine ⟨s/680,by positivity,?_⟩
  filter_upwards [(orders_top (by decide : 1<16)).eventually pack,eventually_gt_atTop 0] with d h hd
  obtain ⟨M,b,j,_⟩ := five_point_model d hd
  obtain ⟨F,sep,size⟩ := h M
  have eq : (M.master.card:ℝ)*680=(16^d+1).choose 3 := by exact_mod_cast j
  refine ⟨F,fun H hH => (sep.1 H hH).1,?_,?_⟩
  · intro H hH K hK ne g
    have bound := sep.2 H hH K hK ne g
    rw [b] at bound
    rw [←eq]
    convert bound using 1
    push_cast
    ring
  · rw [←eq]
    convert size using 1
    congr 1
    ring

#print axioms subline_tower_packing
#print axioms five_point_packing
end
end Erdos722.BlockRefinements
