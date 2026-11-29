import Green53SelectedSampleAverages
import Green51FiniteIncidenceMoments

/-! # Moments of the fraction of labels satisfying a coverage test -/

open scoped Pointwise

open Finset Filter Real
open scoped Topology Classical
namespace Green51BalancedOmissions

theorem label_factorial_moment {X : ℕ → Type*} [∀ n,Fintype (X n)] (L : ℕ → ℕ)
    (G : ∀ n,X n → Finset (Fin (L n))) (grow : Tendsto L atTop atTop) (r : ℕ) {a : ℝ}
    (choices : ∀ I : ∀ n,Finset (Fin (L n)),(∀ᶠ n in atTop,(I n).card=r) →
      Tendsto (fun n => event_mean (fun x => I n⊆G n x)) atTop (𝓝 a)) :
    Tendsto (fun n => finite_mean (fun x => ((G n x).card.choose r:ℝ))/(L n:ℝ)^r) atTop
      (𝓝 (a/r.factorial)) := by
  classical
  let A := fun n => (univ : Finset (Fin (L n))).powersetCard r
  let p := fun n (I : Finset (Fin (L n))) => event_mean (fun x => I⊆G n x)
  have non : ∀ᶠ n in atTop,(A n).Nonempty := by
    filter_upwards [grow.eventually_ge_atTop r] with n hn
    exact powersetCard_nonempty.mpr (by simpa using hn)
  have avg := selected_sample_average A p non fun I good =>
    choices I (good.mono fun n h => (mem_powersetCard.mp h).2)
  have lim := avg.mul ((choose_normalized r).comp grow)
  rw [show a*(1/(r.factorial:ℝ))=a/r.factorial by ring] at lim
  apply lim.congr'
  filter_upwards [non] with n hn
  have c : (A n).card=(L n).choose r := by simp [A]
  have pos : 0<((A n).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have eq' := subset_moment (univ : Finset (Fin (L n))) (G n) (fun _ => subset_univ _) r
  change (∑ i∈A n,p n i)/((A n).card:ℝ)*(((L n).choose r:ℝ)/(L n:ℝ)^r)=_
  rw [eq',←c,div_mul_div_comm,div_eq_mul_inv]
  change _=(∑ i∈A n,p n i)/(L n:ℝ)^r
  field_simp

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.label_factorial_moment
