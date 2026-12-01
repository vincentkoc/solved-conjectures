import FernandesAutomorphismBound
import FernandesLikelihood

/-! Uniform transfer from ordinary symmetric-group generation to Fernandes' groups. -/

set_option pp.fullNames true

namespace Arxiv.«2605.12342».GeneratingPairs

open Filter Topology

theorem automorphism_fraction {n : ℕ} (hn : 2 ≤ n) :
    (Nat.card (Sym n ≃* Sym n):ℝ)/(Nat.card (Sym n):ℝ)^2 ≤ 2/n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let _ : NeZero k := ⟨by omega⟩
  have hc : Nat.card (Sym (k+1))=(k+1)*Nat.card (Sym k) := by
    simpa [Nat.card_prod] using Nat.card_congr (Equiv.Perm.decomposeFin (n:=k))
  have hr : (Nat.card (Sym (k+1)):ℝ)=((k:ℝ)+1)*Nat.card (Sym k) := by exact_mod_cast hc
  have ha : (Nat.card (Sym (k+1) ≃* Sym (k+1)):ℝ) ≤
      2*Nat.card (Sym (k+1))*Nat.card (Sym k) := by exact_mod_cast automorphism_bound k
  have hp : 0 < (Nat.card (Sym (k+1)):ℝ) := by exact_mod_cast Nat.card_pos
  simp only [Nat.cast_succ]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) (by positivity)).mpr
  calc
    _ ≤ (2*Nat.card (Sym (k+1))*Nat.card (Sym k))*((k:ℝ)+1) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = 2*(Nat.card (Sym (k+1)):ℝ)^2 := by
      rw [hr]
      ring

theorem transfer_error {m n : ℕ} (hn : 5 ≤ n) (hmn : n ≤ m) :
    |likelihood (gammaSubgroup m n)-4/3*likelihood (Sym m)*likelihood (Sym n)| ≤ 8/n := by
  rcases eq_or_lt_of_le hmn with rfl|hlt
  · rw [diagonal_likelihood hn]
    let a : ℝ := (Nat.card (Sym n ≃* Sym n):ℝ)/(Nat.card (Sym n):ℝ)^2
    let p := likelihood (Sym n)
    change |4/3*p^2-4*a*p-4/3*p*p| ≤ 8/(n:ℝ)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hp := likelihood_mem (G:=Sym n)
    rw [show 4/3*p^2-4*a*p-4/3*p*p= -(4*a*p) by ring,abs_neg,abs_of_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) ha) hp.1)]
    calc
      4*a*p ≤ 4*a*1 := mul_le_mul_of_nonneg_left hp.2 (mul_nonneg (by norm_num) ha)
      _ ≤ 4*(2/(n:ℝ)) := by simpa only [mul_one,a] using mul_le_mul_of_nonneg_left (automorphism_fraction (by omega : 2 ≤ n)) (by norm_num : (0:ℝ) ≤ 4)
      _ = _ := by ring
  · rw [unequal_likelihood (by omega) (by omega) hlt,sub_self,abs_zero]
    positivity

theorem dixon_transfer (hD : Tendsto (fun n : ℕ => likelihood (Sym n)) atTop (𝓝 (3/4:ℝ)))
    (m n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hmn : ∀ᶠ k in atTop,n k ≤ m k) :
    Tendsto (fun k => likelihood (gammaSubgroup (m k) (n k))) atTop (𝓝 (3/4:ℝ)) := by
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono' atTop hmn hn
  have ha := (hD.comp hm)
  have hb := (hD.comp hn)
  have hc : Tendsto (fun k => 4/3*likelihood (Sym (m k))*likelihood (Sym (n k))) atTop
      (𝓝 (3/4:ℝ)) := by
    convert ((tendsto_const_nhds (x:=(4/3:ℝ))).mul ha).mul hb using 1 <;> norm_num
  have hd : Tendsto (fun k => (8:ℝ)/(n k:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 8).comp hn
  have he : Tendsto (fun k => likelihood (gammaSubgroup (m k) (n k))-
      4/3*likelihood (Sym (m k))*likelihood (Sym (n k))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hd
    filter_upwards [hn.eventually_ge_atTop 5,hmn] with k hk hkm
    exact transfer_error hk hkm
  simpa using he.add hc

#print axioms Arxiv.«2605.12342».GeneratingPairs.transfer_error
#print axioms Arxiv.«2605.12342».GeneratingPairs.dixon_transfer

end Arxiv.«2605.12342».GeneratingPairs
