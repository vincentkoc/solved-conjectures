import Erdos478CriticalLogarithmicScales

/-! # One ordinary density-one prime set for every scale above a divergent cutoff -/
namespace Erdos478.LogFarey
open Finset Real Filter Topology AnchorQuotients
open scoped Classical
noncomputable section

def tailLevel (K : ℕ → ℕ) (X : ℕ) := sInf (K '' Set.Ici X.sqrt)

theorem tail_level_le {K : ℕ → ℕ} {X p : ℕ} (hi : sqrt (X:ℝ)≤p) : tailLevel K X≤K p :=
  Nat.sInf_le ⟨p,by exact_mod_cast nat_sqrt_le_real_sqrt.trans hi,rfl⟩

theorem tail_level_grows {K : ℕ → ℕ} (grows : Tendsto K atTop atTop) : Tendsto (tailLevel K) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨P,cut⟩ := eventually_atTop.mp ((tendsto_atTop.mp grows) b)
  filter_upwards [eventually_ge_atTop (P*P)] with X big
  have low := Nat.le_sqrt.mpr big
  have inside : tailLevel K X∈K '' Set.Ici X.sqrt := Nat.sInf_mem ⟨K X.sqrt,X.sqrt,Set.mem_Ici.mpr (le_refl X.sqrt),rfl⟩
  obtain ⟨p,ge,eq⟩ := inside
  exact eq ▸ cut p (low.trans ge)

def Good (K : ℕ → ℕ) (p : ℕ) := ∀ k,K p≤k → 0<limits k p → 0<span p →
    (8:ℝ)^k*weightedScore 1 0 p (limits k p) (span p)<1

theorem not_good (K : ℕ → ℕ) (X : ℕ) :
    (Nat.primesLE X).filter (fun p => ¬Good K p)=badLevels limits span K X := by
  ext p
  simp only [badLevels,Good,mem_filter,not_forall,exists_prop,not_lt]

theorem maximal_count (K : ℕ → ℕ) {X : ℕ} (big : 2≤X) (logX : 2≤log (X:ℝ)) :
    (((Nat.primesLE X).filter (fun p => ¬Good K p)).card:ℝ)*log X≤
    (sqrt X+1)*log X+2*(144*X*(2*(1/2:ℝ)^(tailLevel K X))) := by
  rw [not_good]
  apply maximal_cost (by omega) (denom (2*logScale X)) (length (2*logScale X)) (by positivity)
  · intro p mem hi
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp mem
    exact ⟨tail_level_le hi,cap_scales logX pr le hi⟩
  · exact clip_cost big logX

theorem maximal_density {K : ℕ → ℕ} (grows : Tendsto K atTop atTop) :
    Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => ¬Good K p)).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  apply PrimeSpacing.density_zero_of_count (W:=fun X : ℕ => 144*X*(2*(1/2:ℝ)^(tailLevel K X)))
  · filter_upwards [eventually_ge_atTop 2,((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2)] with X big lg
    exact maximal_count K big lg
  · have dec := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).comp (tail_level_grows grows)
    apply (show Tendsto (fun X : ℕ => 288*(1/2:ℝ)^(tailLevel K X)) atTop (𝓝 0) from by simpa only [mul_zero,Function.comp_apply] using dec.const_mul 288).congr'
    filter_upwards [eventually_ge_atTop 1] with X hx
    have ne : (X:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring

#print axioms maximal_count
#print axioms maximal_density
end
end Erdos478.LogFarey
