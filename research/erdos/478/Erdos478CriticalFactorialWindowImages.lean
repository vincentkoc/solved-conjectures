import Erdos478CriticalFareyPrimeDensity
import Erdos478ClippedFareyImageArea

/-! # Near-injectivity on complete critical Farey windows simultaneously at every finer scale -/
namespace Erdos478.LogFarey
open Finset Real Filter Topology AnchorQuotients RisingOverlaps WeightedOverlaps
open scoped Classical
noncomputable section

theorem critical_intervals {p : ℕ} (pr : p.Prime) (large : 4≤p) (lp : 1≤log (p:ℝ))
    {K : ℕ → ℕ} (reg : Good K p) {k : ℕ} (lev : K p≤k)
    (wide : 8≤(logScale p)^(1/10:ℝ)/(2:ℝ)^k) :
    let q := limits k p
    let h := span p
    let I := fareyIntervals p q h
    I⊆Ico 1 p ∧ I.card=(∑ j∈Icc 2 q,j.totient)*(h+1) ∧
    (logScale p)^(2/5:ℝ)/(4:ℝ)^k≤2304*(I.card:ℝ) ∧
    (I.card:ℝ)-((I.image fun i => i.factorial%p).card:ℝ)≤I.card*(3/(4:ℝ)^k+1/sqrt ((8:ℝ)^k)) := by
  let _ : Fact p.Prime := ⟨pr⟩
  let y := logScale p
  let x := y^(1/10:ℝ)/(2:ℝ)^k
  let z := y^(1/5:ℝ)
  let q := limits k p
  let h := span p
  have xp : (0:ℝ)<p := Nat.cast_pos.mpr pr.pos
  have yp : 0<y := div_pos xp (by linarith)
  have y1 : 1≤y := by
    change 1≤(p:ℝ)/log p
    rw [le_div_iff₀ (by linarith : 0<log (p:ℝ)),one_mul]
    linarith [log_le_sub_one_of_pos xp]
  have yp' : y≤p := div_le_self xp.le lp
  have qn : 0<q := Nat.le_floor (by simpa only [Nat.cast_one,Nat.reduceSucc] using (show (1:ℝ)≤(logScale p)^(1/10:ℝ)/(2:ℝ)^k by linarith only [wide]))
  have hn : 0<h := Nat.le_floor (by simpa using one_le_rpow y1 (by norm_num : (0:ℝ)≤1/5))
  have qmax : q≤powerWindow (1/10) p := Nat.floor_le_floor ((div_le_self (rpow_nonneg yp.le _) (one_le_pow₀ (by norm_num))).trans (rpow_le_rpow yp.le yp' (by norm_num)))
  have hmax : h≤powerWindow (1/5) p := Nat.floor_le_floor (rpow_le_rpow yp.le yp' (by norm_num))
  obtain ⟨qp,v,sep⟩ := separated_powers (a:=1/10) (b:=1/5) (by norm_num) (by norm_num) (by norm_num) large
  have qh : q*h<p := (Nat.mul_le_mul qmax hmax).trans_lt v
  have dis : q^2*(h+1)≤p := (Nat.mul_le_mul (Nat.pow_le_pow_left qmax 2) (Nat.add_le_add_right hmax 1)).trans sep
  have root : sqrt (weightedScore 1 0 p q h)≤1/sqrt ((8:ℝ)^k) := by
    have bound := reg k lev qn hn
    apply (sqrt_le_left (by positivity)).mpr
    rw [div_pow,one_pow,sq_sqrt (by positivity)]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using bound.le)
  have geo : ((2:ℝ)^k)^2=(4:ℝ)^k := by rw [←pow_mul,Nat.mul_comm k 2,pow_mul];norm_num
  have zpow : (y^(1/10:ℝ))^2=z := by rw [←rpow_mul_natCast yp.le];norm_num [z]
  have xx : x^2=z/(4:ℝ)^k := by rw [show x=y^(1/10:ℝ)/2^k from rfl,div_pow,zpow,geo]
  have upper : (q:ℝ)≤x := Nat.floor_le (by positivity)
  have lower : z≤(h:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have density : (q:ℝ)^2≤(h+1:ℝ)*(1/(4:ℝ)^k) := (pow_le_pow_left₀ (Nat.cast_nonneg _) upper 2).trans
    (xx ▸ (by simpa only [mul_one_div] using div_le_div_of_nonneg_right lower (by positivity)))
  obtain ⟨inside,count,loss⟩ := cut_image (qmax.trans_lt qp) qh dis density root
  have area := cut_area wide (show q=⌊x⌋₊ from rfl) (rpow_nonneg yp.le (1/5)) (show h=⌊z⌋₊ from rfl) count
  have prod : x^2*z=y^(2/5:ℝ)/(4:ℝ)^k := by
    rw [xx,div_mul_eq_mul_div,show z*z=y^(2/5:ℝ) from by dsimp [z];rw [←rpow_add yp];norm_num]
  refine ⟨inside,count,prod ▸ area,?_⟩
  simpa only [mul_one_div] using loss

#print axioms critical_intervals
end
end Erdos478.LogFarey
