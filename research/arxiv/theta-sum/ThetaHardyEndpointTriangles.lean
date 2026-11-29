import ThetaHardyHyperbolicEndpoint
import ThetaHardyPowerFunction

/-! The reciprocal product cutoff is the partial sum of the signed moment Dirichlet series. -/
noncomputable section
open Finset Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyEndpointTriangles
open ThetaHardyEndpointRows ThetaHardyHyperbolicEndpoint ThetaRowCorrelations ThetaProfiniteUnits
open ThetaSignedExtremeSpectrum ThetaHardyPowerFunction

def triangle (N : ℕ) := ((Icc 1 N) ×ˢ (Icc 2 N)).filter (fun z => z.1*z.2 ≤ N)
def atom (z : ℕ×ℕ) : H := weight z • lift z.2 (fun n => (wave n z.2 z.1 : ℝ))

lemma mem {N : ℕ} {z : ℕ×ℕ} : z∈triangle N ↔ 0 < z.1 ∧ 2 ≤ z.2 ∧ z.1*z.2 ≤ N := by
  simp only [triangle,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨h,j⟩,e⟩;exact ⟨h.1,j.1,e⟩
  · rintro ⟨h,j,e⟩
    have a := Nat.le_mul_of_pos_right z.1 (show 0 < z.2 by omega)
    have b := Nat.le_mul_of_pos_left z.2 h
    exact ⟨⟨⟨h,a.trans e⟩,⟨j,b.trans e⟩⟩,e⟩

lemma row_expansion {b : ℕ} (K : ℕ) :
    (1/(b:ℝ)) • ThetaHardyEndpointRows.term b K = ∑ i ∈ range K,atom (i+1,b) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (1/(b:ℝ)) (ThetaHardyEndpointRows.term b K),
    lift_ae b (row b K), Lp.coeFn_fun_finsetSum (range K) (fun i => atom (i+1,b)),
    (eventually_all_finset (range K)).mpr (fun i _ => (Lp.coeFn_smul (weight (i+1,b))
      (lift b (fun n => (wave n b (i+1):ℝ)))).and (lift_ae b (fun n => (wave n b (i+1):ℝ))))] with x hq hr hs he
  rw [hq,hs]
  change (1/(b:ℝ))*ThetaHardyEndpointRows.term b K x=_
  rw [show ThetaHardyEndpointRows.term b K x=cylinder b (row b K) x from hr]
  unfold ThetaProfiniteUnits.cylinder row
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hx := (he i hi).1
  change atom (i+1,b) x=weight (i+1,b)*lift b (fun n => (wave n b (i+1):ℝ)) x at hx
  rw [hx,(he i hi).2]
  simp [ThetaProfiniteUnits.cylinder,weight,one_div,mul_inv_rev,mul_assoc]

lemma expand (N : ℕ) : cutoff N = ∑ z ∈ triangle N,atom z := by
  unfold cutoff sections triangle
  simp_rw [row_expansion]
  rw [sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro b hb
  have bp : 0 < b := by have := (mem_Icc.mp hb).1;omega
  rw [←sum_filter]
  refine sum_bij' (fun i _ => i+1) (fun u _ => u-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := mem_range.mp hi
    have m := (Nat.le_div_iff_mul_le bp).mp (show i+1 ≤ N/b by omega)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos i,(Nat.le_mul_of_pos_right _ bp).trans m⟩,m⟩
  · intro u hu
    have h := (mem_Icc.mp (mem_filter.mp hu).1).1
    have j := (Nat.le_div_iff_mul_le bp).mpr (mem_filter.mp hu).2
    exact mem_range.mpr (by omega)
  · intros;omega
  · intro u hu;have := (mem_Icc.mp (mem_filter.mp hu).1).1;omega
  · intros;rfl

lemma nesting (N : ℕ) : triangle N ⊆ triangle (N+1) :=
  fun _ h => mem.mpr ⟨(mem.mp h).1,(mem.mp h).2.1,(mem.mp h).2.2.trans (Nat.le_succ _)⟩

theorem layers (w : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range N,w (i+1) • (cutoff (i+1)-cutoff i)=
      ∑ z ∈ triangle N,w (z.1*z.2) • atom z := by
  induction N with
  | zero => simp [triangle]
  | succ N ih =>
    rw [sum_range_succ,ih,expand (N+1),expand N,
      ←sum_sdiff_eq_sub (nesting N),smul_sum]
    have eq := sum_sdiff (f:=fun z : ℕ×ℕ => w (z.1*z.2) • atom z) (nesting N)
    rw [add_comm]
    convert eq using 2
    apply sum_congr rfl
    intro z hz
    have p := mem.mp (mem_sdiff.mp hz).1
    have H : z.1*z.2=N+1 := by
      have h : ¬z.1*z.2 ≤ N := fun h => (mem_sdiff.mp hz).2 (mem.mpr ⟨p.1,p.2.1,h⟩)
      omega
    rw [H]

#print axioms expand
#print axioms layers
end Arxiv.«2501.03234».ThetaHardyEndpointTriangles
