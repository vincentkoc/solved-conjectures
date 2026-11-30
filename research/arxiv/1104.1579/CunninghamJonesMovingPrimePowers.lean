import CunninghamJonesSmoothTowerBudget
import Mathlib.Data.Nat.Find

/-! Each Jones parameter can use its own smooth-degree cutoff. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical Topology
noncomputable section

def fits (D n t E : ℕ) : Prop :=
  2*n*towerCost D*(E+1)^D.primeFactors.card≤Nat.log 2 t

def movingTower (D n T : ℕ) : Finset (ℕ×ℕ) :=
  (towerPairs D (Nat.log 2 T) T).filter (fun x => ∃ E, fits D n x.2 E ∧ x.1∣D^E)

private theorem exponent_le {D n T E : ℕ} (big : 1<D) (hn : 0<n)
    (ok : fits D n T E) : E≤Nat.log 2 T := by
  have h : 0<D.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr big)
  have cost : 0<towerCost D := by unfold towerCost;omega
  have le := Nat.le_self_pow h.ne' (E+1)
  have fee : 0<2*n*towerCost D := by positivity
  exact (Nat.le_succ E).trans (le.trans ((Nat.le_mul_of_pos_left _ fee).trans ok))

theorem mem_movingTower {D n T j t : ℕ} (big : 1<D) (hn : 0<n) : (j,t)∈movingTower D n T ↔
    t≤T ∧ bad t j ∧ ∃ E, fits D n t E ∧ j∣D^E := by
  simp only [movingTower,mem_filter,mem_towerPairs]
  constructor
  · exact fun h => ⟨h.1.2.1,h.1.2.2,h.2⟩
  · rintro ⟨le,bad,⟨E,ok,div⟩⟩
    have h := (exponent_le big hn ok).trans (Nat.log_mono_right le)
    exact ⟨⟨Nat.mem_divisors.mpr ⟨div.trans (pow_dvd_pow _ h),pow_ne_zero _ (by omega)⟩,le,bad⟩,E,ok,div⟩

theorem moving_tower_subpower {D n : ℕ} (big : 1<D) (odd : Odd D) (hn : 0<n) :
    ∀ᶠ T : ℕ in atTop, (movingTower D n T).card^n≤T := by
  filter_upwards [smooth_box_subpower (n:=n) big odd,
    log_two_tendsto.eventually_ge_atTop (2*n*towerCost D)] with T counts wide
  let A := Nat.findGreatest (fits D n T) (Nat.log 2 T)
  have zero : fits D n T 0 := by simpa [fits] using wide
  have allowed : fits D n T A := Nat.findGreatest_spec (Nat.zero_le _) zero
  have sub : movingTower D n T ⊆ towerPairs D A T := by
    rintro ⟨j,t⟩ h
    obtain ⟨ht,bad,E,ok,div⟩ := (mem_movingTower big hn).mp h
    have atT : fits D n T E := ok.trans (Nat.log_mono_right ht)
    have le : E≤A := Nat.le_findGreatest (exponent_le big hn atT) atT
    exact mem_towerPairs.mpr ⟨Nat.mem_divisors.mpr ⟨div.trans (pow_dvd_pow D le),pow_ne_zero _ (by omega)⟩,ht,bad⟩
  exact (Nat.pow_le_pow_left (card_le_card sub) n).trans (counts A allowed)

def powerFailures (q n T : ℕ) := (failures T T).filter (fun x =>
  (∃ e : ℕ, q^e=x.1) ∧ x.1^(4*n*towerCost q)≤x.2)

theorem power_degree_subpower {q n : ℕ} (prime : q.Prime) (odd : Odd q) (hn : 0<n) :
    ∀ᶠ T : ℕ in atTop, (powerFailures q n T).card^n≤T := by
  filter_upwards [smooth_box_subpower (n:=n) prime.one_lt odd,
    log_two_tendsto.eventually_ge_atTop (2*n*towerCost q)] with T estimates wide
  let E := Nat.log 2 T/(2*n*towerCost q)-1
  have cost : 0<towerCost q := by unfold towerCost;omega
  have fee : 0<2*n*towerCost q := by positivity
  have paid : 1≤Nat.log 2 T/(2*n*towerCost q) := (Nat.le_div_iff_mul_le fee).mpr (by simpa using wide)
  have budget : fits q n T E := by
    simp only [fits,prime.primeFactors,card_singleton,pow_one]
    change 2*n*towerCost q*(Nat.log 2 T/(2*n*towerCost q)-1+1)≤_
    rw [Nat.sub_add_cancel paid,Nat.mul_comm]
    exact Nat.div_mul_le_self ..
  have sub : powerFailures q n T ⊆ towerPairs q E T := by
    rintro ⟨j,t⟩ h
    obtain ⟨inside,⟨e,je⟩,bound⟩ := mem_filter.mp h
    change q^e=j at je
    obtain ⟨_,ht,bad⟩ := mem_failures.mp inside
    have epaid : e+1≤Nat.log 2 T/(2*n*towerCost q) := by
      cases e with
      | zero => exact paid
      | succ k =>
        have pay : (k+1)*(4*n*towerCost q)≤Nat.log 2 T := by
          apply Nat.le_log_of_pow_le (by decide)
          rw [pow_mul]
          exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left prime.two_le (k+1)) _).trans (je ▸ bound.trans ht)
        apply (Nat.le_div_iff_mul_le fee).mpr
        nlinarith only [pay,Nat.mul_le_mul_left (2*n*towerCost q) (show 1≤k+1 by omega)]
    have le : e≤E := by dsimp [E];omega
    exact mem_towerPairs.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [←je];exact pow_dvd_pow q le,pow_ne_zero _ prime.ne_zero⟩,ht,bad⟩
  exact (Nat.pow_le_pow_left (card_le_card sub) n).trans (estimates E budget)

#print axioms mem_movingTower
#print axioms moving_tower_subpower
#print axioms power_degree_subpower
end
end CunninghamChain.JonesFactorCounting
