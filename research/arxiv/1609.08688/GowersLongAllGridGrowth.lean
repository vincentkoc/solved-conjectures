import GowersLongWordRates
import GowersLongFiniteRealization

/-! # Transferring word-type growth to every sufficiently large ambient grid -/

open Finset Filter Real
open scoped Topology
namespace Arxiv.«1609.08688».TypeClasses

private theorem shifted_rate (N : ℕ → ℕ) {B : ℝ}
    (h : Tendsto (fun r : ℕ => log (N r:ℝ)/r) atTop (𝓝 B)) :
    Tendsto (fun r : ℕ => log (N (r+1):ℝ)/r) atTop (𝓝 B) := by
  have h1 : Tendsto (fun r : ℕ => (1:ℝ)+1/r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have lim := (h.comp (tendsto_add_atTop_nat 1)).mul h1
  rw [mul_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  dsimp [Function.comp_def]
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  <;> ring

private theorem unbounded_rate (N : ℕ → ℕ) (hp : ∀ r, 0 < N r) {B : ℝ} (hb : 0 < B)
    (h : Tendsto (fun r : ℕ => log (N r:ℝ)/r) atTop (𝓝 B)) : Tendsto N atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  have growth : Tendsto (fun r : ℕ => (B/2)*(r:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by positivity)
  filter_upwards [h.eventually_const_lt (half_lt_self hb),growth.eventually_ge_atTop (log (a+1:ℝ)),
    eventually_gt_atTop (0:ℕ)] with r hi big rp
  have rp' : (0:ℝ) < r := by exact_mod_cast rp
  have np : (0:ℝ) < N r := by exact_mod_cast hp r
  have logs := big.trans_lt ((lt_div_iff₀ rp').mp hi)
  have val := (log_lt_log_iff (by positivity) np).mp logs
  exact_mod_cast (show (a:ℝ) ≤ (N r:ℝ) by linarith)

private theorem cutoff_transfer (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ᶠ r : ℕ in atTop, (N (r+1):ℝ)^e < maximalLength (N r)) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^e < maximalLength n := by
  obtain ⟨start,hs⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N start)] with n hn
  have ex : ∃ j : ℕ, n < N (start+j) := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp (hN.eventually_gt_atTop n)
    exact ⟨a,ha _ (by omega)⟩
  classical
  let j := Nat.find ex
  have hj : n < N (start+j) := Nat.find_spec ex
  obtain ⟨i,hi⟩ : ∃ i, j=i+1 := by
    cases h' : j with
    | zero => simp [h',not_lt_of_ge hn] at hj
    | succ i => exact ⟨i,rfl⟩
  have small : N (start+i) ≤ n := le_of_not_gt (Nat.find_min ex (show i < j by omega))
  have big : n < N (start+i+1) := by simpa only [hi,Nat.add_assoc] using hj
  have lower := Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast big.le : (n:ℝ) ≤ N (start+i+1)) he
  exact (lower.trans_lt (hs (start+i) (by omega))).trans_le (by exact_mod_cast original_mono small)

theorem all_grid_exponent {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
    {k : ℕ} (t : A → Fin 3 → B) (ht : ∀ a b, a < b → lt₂ (t a) (t b)) (v : Fin k → A)
    (e : ℝ) (he : 0 ≤ e) (hb : 0 < marginalEntropy t v)
    (h : e*marginalEntropy t v < 3*wordEntropy v) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^e < maximalLength n := by
  let N r := typeModulus t (repeatWord r v)
  let C r := (wordClass (repeatWord r v)).card
  have np (r) : 0 < N r := prod_pos fun _ _ => card_pos.mpr
    ⟨(wordOfPerm _ 1).val,(wordOfPerm _ 1).property⟩
  have cp (r) : 0 < C r := card_pos.mpr ⟨(wordOfPerm _ 1).val,(wordOfPerm _ 1).property⟩
  have box := box_log_rate t v
  apply cutoff_transfer N (unbounded_rate N np hb box) he
  have rate := (shifted_rate N box).const_mul e
  filter_upwards [rate.eventually_lt ((class_log_rate v).const_mul 3) h,
    eventually_gt_atTop (0:ℕ)] with r hr rp
  change e*(log (N (r+1):ℝ)/r) < 3*(log (C r:ℝ)/r) at hr
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right (by exact_mod_cast rp : (0:ℝ)<r)] at hr
  have npos : (0:ℝ) < N (r+1) := by exact_mod_cast np _
  have cpos : (0:ℝ) < C r := by exact_mod_cast cp _
  have strict : (N (r+1):ℝ)^e < (C r:ℝ)^3 := by
    apply (log_lt_log_iff (rpow_pos_of_pos npos _) (pow_pos cpos 3)).mp
    simpa only [log_rpow npos,log_pow,Nat.cast_ofNat] using hr
  exact strict.trans_le (by exact_mod_cast permuted_word_bound t ht (repeatWord r v))

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.all_grid_exponent
