import CunninghamJonesLogarithmicBudget

/-! Jones parameters with a reducible polynomial below their own logarithmic degree cutoff. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical

noncomputable def movingFailures (T : ℕ) :=
  (failures (Nat.log 2 T) T).filter (fun v => v.1≤frontier v.2)

theorem mem_moving {j t T : ℕ} : (j,t)∈movingFailures T ↔
    1≤j ∧ j≤frontier t ∧ t≤T ∧ bad t j := by
  simp only [movingFailures,mem_filter,mem_failures]
  constructor
  · tauto
  · rintro ⟨jp,cut,ht,bad⟩
    exact ⟨⟨⟨jp,cut.trans ((Nat.sub_le ..).trans (Nat.log_mono_right ht))⟩,ht,bad⟩,cut⟩

private theorem frontier_shift {t T : ℕ} (bound : t≤T)
    (big : 8*(Nat.log 2 (Nat.log 2 T+2)+1)≤Nat.log 2 T) : frontier t≤frontier T+4 := by
  let a := Nat.log 2 t
  let b := Nat.log 2 T
  let u := Nat.log 2 (a+2)+1
  let v := Nat.log 2 (b+2)+1
  have le : a≤b := Nat.log_mono_right bound
  change 8*v≤b at big
  change a-4*u≤b-4*v+4
  by_cases lower : 2*a≤b
  · omega
  · have d : b+2≤(a+2)*2 := by omega
    have shift := Nat.log_mono_right (b:=2) d
    rw [Nat.log_mul_base (by decide) (by omega)] at shift
    have : v≤u+1 := by dsimp [u,v];omega
    omega

theorem moving_parameter_count :
    ∀ᶠ T : ℕ in atTop, (Nat.log 2 T+2)*(movingFailures T).card≤4608*T := by
  have grow : Tendsto (fun T : ℕ => Nat.log 2 T+2) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_add_right (Nat.log 2 T) 2) log_two_tendsto
  filter_upwards [grow.eventually (log_payment 16 1),log_two_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℕ)] with T fee big tp
  let L := Nat.log 2 T
  let D := Nat.log 2 (L+2)+1
  have heavy : 8*D≤L := by change 16*D^1≤L+2 at fee;rw [pow_one] at fee;change 2≤L at big;omega
  have sub : movingFailures T⊆failures (frontier T+4) T := by
    rintro ⟨j,t⟩ hit
    obtain ⟨jp,budget,bound,bad⟩ := mem_moving.mp hit
    exact mem_failures.mpr ⟨⟨jp,budget.trans (frontier_shift bound heavy)⟩,bound,bad⟩
  have dpos : 1≤D := Nat.le_add_left 1 _
  have jle : frontier T+4+2≤L+2 := by change L-4*D+4+2≤L+2;omega
  have low : L+2≤2^D := (Nat.lt_pow_succ_log_self (by decide) _).le
  have fit : (L+2)^4*2^(frontier T)≤T := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low 4)).trans
    rw [←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by change D*4+(L-4*D)≤L;omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have main := (card_le_card sub).trans (logarithmic_degree_count (frontier T+4) T)
  calc (L+2)*(movingFailures T).card ≤ (L+2)*(288*(L+1)*(frontier T+4+2)^2*2^(frontier T+4)) :=
         Nat.mul_le_mul_left _ main
       _ ≤ (L+2)*(288*(L+2)*(L+2)^2*2^(frontier T+4)) := by gcongr;omega
       _ = 4608*((L+2)^4*2^(frontier T)) := by rw [pow_add];ring
       _ ≤ _ := Nat.mul_le_mul_left _ fit

#print axioms mem_moving
#print axioms moving_parameter_count
end CunninghamChain.JonesFactorCounting
