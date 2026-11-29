import ThetaDirichletEuler
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Uniform convergence of the correction Euler product as the conductor and character vary. -/
namespace Arxiv.«2501.03234».ThetaUniformCorrectionProduct
open Finset Filter DirichletCharacter ThetaDirichletEuler
noncomputable section

theorem increment {ι : Type*} (u : ι → ℂ) (a : ι → ℝ) (h : ∀ i,‖u i‖≤a i)
    {s t : Finset ι} (hst : s⊆t) :
    ‖(∏ i∈t,(1+u i))-(∏ i∈s,(1+u i))‖ ≤ (∏ i∈t,(1+a i))-(∏ i∈s,(1+a i)) := by
  classical
  have bound (v : Finset ι) : ‖∏ i∈v,(1+u i)‖ ≤ ∏ i∈v,(1+a i) := by
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (norm_add_le ..).trans (by simpa using h i)
  have step (v : Finset ι) (j : ι) (hj : j∉v)
      (ih : ‖(∏ i∈v,(1+u i))-(∏ i∈s,(1+u i))‖ ≤ (∏ i∈v,(1+a i))-(∏ i∈s,(1+a i))) :
      ‖(∏ i∈insert j v,(1+u i))-(∏ i∈s,(1+u i))‖ ≤ (∏ i∈insert j v,(1+a i))-(∏ i∈s,(1+a i)) := by
    rw [prod_insert hj,prod_insert hj]
    have eq : (1+u j)*(∏ i∈v,(1+u i))-(∏ i∈s,(1+u i)) =
      u j*(∏ i∈v,(1+u i))+((∏ i∈v,(1+u i))-(∏ i∈s,(1+u i))) := by ring
    rw [eq]
    apply (norm_add_le ..).trans
    rw [norm_mul]
    have z := mul_le_mul (h j) (bound v) (norm_nonneg _) ((norm_nonneg _).trans (h j))
    linarith only [z,ih]
  have aux (v : Finset ι) (hd : Disjoint v s) :
      ‖(∏ i∈v∪s,(1+u i))-(∏ i∈s,(1+u i))‖ ≤ (∏ i∈v∪s,(1+a i))-(∏ i∈s,(1+a i)) := by
    induction v using Finset.induction_on with
    | empty => simp
    | @insert j v hj ih =>
      obtain ⟨hj₁,hv⟩ := Finset.disjoint_insert_left.mp hd
      simpa only [insert_union] using step (v∪s) j (by simp [hj,hj₁]) (ih hv)
  simpa [sdiff_union_of_subset hst] using aux (t\s) sdiff_disjoint

theorem tail {ι : Type*} (a : ι → ℝ) (ha : Summable a) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ s : Finset ι in atTop,∀ u : ι → ℂ, (∀ j,‖u j‖≤a j) →
      ‖(∏' j,(1+u j))-(∏ j∈s,(1+u j))‖ < ε := by
  have H := (Real.multipliable_one_add_of_summable ha).hasProd
  filter_upwards [H.eventually (Metric.ball_mem_nhds _ he)] with s hs
  intro u hu
  have U := (multipliable_one_add_of_summable (ha.of_nonneg_of_le (fun j => norm_nonneg _) hu)).hasProd
  have lim := (U.sub_const (∏ i∈s,(1+u i))).norm
  have e := le_of_tendsto_of_tendsto lim (H.sub_const (∏ i∈s,(1+a i))) <|
    (eventually_ge_atTop s).mono (fun t ht => increment u a hu ht)
  apply e.trans_lt
  have h : |(∏ i∈s,(1+a i))-(∏' i,(1+a i))| < ε := hs
  linarith only [(abs_lt.mp h).1]

def major (t : Nat.Primes) : ℝ := 8/((t.val:ℝ)^2)
def correction {q : ℕ} (χ : DirichletCharacter ℂ q) (t : Nat.Primes) : ℂ :=
    factor χ t.val/((t.val:ℂ)^2-1)
def partialCorrection {q : ℕ} (s : Finset Nat.Primes) (χ : DirichletCharacter ℂ q) :=
    ∏ t∈s,(1+correction χ t)

theorem major_sum : Summable major := by
  have h : Summable (fun p : Nat.Primes => 1/(p.val:ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).subtype _
  change Summable (fun p : Nat.Primes => 8/(p.val:ℝ)^2)
  simpa only [div_eq_mul_inv,one_mul] using h.mul_left 8

theorem bounded {q : ℕ} (χ : DirichletCharacter ℂ q) (t : Nat.Primes) : ‖correction χ t‖ ≤ major t := by
  let v := (t.val:ℝ)
  have hv : 2≤v := by dsimp [v];exact_mod_cast t.property.two_le
  have hz : 0<v-1 := by linarith
  have h₂ : 0<v^2-1 := by nlinarith
  have h := factor_bound χ t.property
  change ‖factor χ t.val‖≤2*(v+1)/(v-1) at h
  have hh : ‖factor χ t.val‖≤6 := h.trans ((div_le_iff₀ hz).mpr (by linarith))
  have eq : ((t.val:ℂ)^2-1)=((v^2-1:ℝ):ℂ) := by simp [v]
  rw [correction,norm_div,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₂,major]
  change ‖factor χ t.val‖/(v^2-1) ≤ 8/v^2
  apply (div_le_div_of_nonneg_right hh h₂.le).trans
  rw [div_le_div_iff₀ h₂ (by positivity : 0<v^2)]
  nlinarith

theorem uniform {ε : ℝ} (he : 0<ε) : ∀ᶠ s : Finset Nat.Primes in atTop,
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),‖(∑' n,weight χ n)-partialCorrection s χ‖<ε := by
  filter_upwards [tail major major_sum he] with s hs
  intro q χ
  rw [product_value]
  exact hs (correction χ) (bounded χ)

#print axioms increment
#print axioms tail
#print axioms uniform
end
end Arxiv.«2501.03234».ThetaUniformCorrectionProduct
