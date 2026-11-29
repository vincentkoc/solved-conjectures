import Erdos722LabelledSubgroupLimits

/-! # Uniform comparison of all subgroup profile events -/

namespace Erdos722.SlopeLimit
open Filter Topology Real
noncomputable section

def eventMass {X : Type*} (w : X → ℝ) (S : Set X) := ∑' x, S.indicator w x

theorem event_distance {X : Type*} {f g : X → ℝ} (hf : Summable f) (hg : Summable g) (S : Set X) :
    |eventMass f S-eventMass g S|≤∑' x, |f x-g x| := by
  classical
  let diff := fun x => S.indicator f x-S.indicator g x
  have ss : Summable diff := (hf.indicator S).sub (hg.indicator S)
  have norm : Summable (fun x => ‖diff x‖) := by
    simpa only [Real.norm_eq_abs] using summable_abs_iff.mpr ss
  have raw : Summable (fun x => |f x-g x|) := summable_abs_iff.mpr (hf.sub hg)
  rw [eventMass,eventMass,←(hf.indicator S).tsum_sub (hg.indicator S),←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm norm).trans
  apply norm.tsum_le_tsum _ raw
  intro x
  by_cases hx : x∈S
  · simp [diff,hx]
  · simp [diff,hx]

theorem selected_fibre {A B : Type*} [Finite A] (f : A → B) (S : Set B) :
    eventMass (fun b => (Nat.card {a : A // f a=b}:ℝ)/Nat.card A) S =
      (Nat.card {a : A // f a∈S}:ℝ)/Nat.card A := by
  classical
  let sample := fun a : {a : A // f a∈S} => f a.1
  have eq (b : B) : S.indicator (fun b => (Nat.card {a : A // f a=b}:ℝ)/Nat.card A) b =
      (Nat.card {a // sample a=b}:ℝ)/Nat.card A := by
    by_cases hb : b∈S
    · rw [Set.indicator_of_mem hb]
      let e : {a : A // f a=b} ≃ {a // sample a=b} :=
        ⟨fun a => ⟨⟨a.1,a.2.symm ▸ hb⟩,a.2⟩, fun a => ⟨a.1.1,a.2⟩,fun _ => rfl,fun _ => rfl⟩
      rw [Nat.card_congr e]
    · rw [Set.indicator_of_notMem hb]
      let : IsEmpty {a // sample a=b} := ⟨fun a => hb (a.2 ▸ a.1.2)⟩
      simp
  exact ((fibre_sum sample).div_const (Nat.card A:ℝ)).congr_fun eq |>.tsum_eq

theorem subgroup_events (e : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set Parts,
      |eventMass (subgroupLaw (2*n+e)) S-eventMass (parityLaw e) S|<ε := by
  filter_upwards [(subgroupLaw_limit e).eventually_lt_const hε,eventually_ge_atTop 1] with n small hn S
  have hs : Summable (weight (2*n+e)) := envelope_summable.of_nonneg_of_le (weight_nonneg _)
    (weight_envelope (by omega))
  exact (event_distance (hs.div_const _) (parityLaw_sum e).summable S).trans_lt small

#print axioms subgroup_events
#print axioms selected_fibre
end
end Erdos722.SlopeLimit