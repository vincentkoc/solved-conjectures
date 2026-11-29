import ThetaDiagonalOuterDeficit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! An integrable odd-inverse-square bound for the outer cotangent deficit. -/
namespace Arxiv.«2501.03234».ThetaOuterCotangentMass
open Real Set Finset Filter MeasureTheory ThetaDiagonalProfile ThetaAllMultiplesProfile ThetaDiagonalOuterDeficit ThetaDivisibleDiagonal
noncomputable section

def u (k : ℕ) : ℝ := 2*(k:ℝ)+1
def piece (k : ℕ) (x : ℝ) := (L/x-kernel x)*kernel (u k*x)
def major (k : ℕ) := (Ioc (0:ℝ) (1/u k)).indicator (fun _ => 1/(2*u k))

private theorem pos (k : ℕ) : 0<u k := by dsimp [u];positivity

theorem compare (k : ℕ) {x : ℝ} (hx : 0<x) : 0≤piece k x ∧ piece k x≤ major k x := by
  have hu := pos k
  have h₁ : 1≤u k := by dsimp [u];linarith only [Nat.cast_nonneg k (α:=ℝ)]
  have hxx : x≤u k*x := by nlinarith only [mul_le_mul_of_nonneg_right h₁ hx.le]
  have hL : 0<L := by dsimp [L];positivity
  refine ⟨mul_nonneg (sub_nonneg.mpr (kernel_upper hx)) (kernel_nonneg (mul_pos hu hx)),?_⟩
  by_cases h : 1≤u k*x
  · unfold piece;rw [vanishes h,mul_zero]
    unfold major;exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · have hz := lt_of_not_ge h
    have hxi : x∈Ioc 0 (1/u k) := ⟨hx,(le_div_iff₀ hu).mpr (by linarith only [hz])⟩
    rw [major,indicator_of_mem hxi]
    let y := π*x/2
    have hy : 0<y := by dsimp [y];positivity
    have hy' : y<π/2 := by dsimp [y];nlinarith only [mul_lt_mul_of_pos_left (hxx.trans_lt hz) pi_pos]
    have hcos : 0<cos y := cos_pos_of_mem_Ioo ⟨by linarith only [hy,pi_pos],hy'⟩
    have hsin := sin_pos_of_pos_of_lt_pi hy (by linarith only [hy',pi_pos])
    have hh : cos y/y≤kernel x := by
      rw [kernel,min_eq_left (hxx.trans_lt hz).le]
      exact div_le_div_of_nonneg_left hcos.le hsin (sin_le hy.le)
    have hc : L/x=y⁻¹ := by dsimp [L,y];rw [inv_div];ring
    have he : L/x-kernel x≤y/2 := by
      apply (sub_le_sub_left hh _).trans;rw [hc,inv_eq_one_div,←sub_div,div_le_iff₀ hy]
      nlinarith only [one_sub_sq_div_two_le_cos (x:=y)]
    have hval := kernel_upper (mul_pos hu hx)
    unfold piece
    apply (mul_le_mul he hval (kernel_nonneg (mul_pos hu hx)) (by positivity)).trans_eq
    dsimp [y,L];field_simp

private theorem major_int (k : ℕ) : IntegrableOn (major k) (Ioi 0) ∧
    (∫ x in Ioi 0,major k x)=1/(2*(u k)^2) := by
  have hu := pos k
  let I := Set.Ioc (0:ℝ) (1/u k)
  have hs : I⊆Ioi 0 := fun _ hx => hx.1
  have hi : Integrable (major k) := (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
  refine ⟨hi.integrableOn,?_⟩
  rw [major,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr hs,setIntegral_const,
    volume_real_Ioc_of_le (by positivity : (0:ℝ)≤1/u k),sub_zero,smul_eq_mul]
  ring

def mass (k : ℕ) := ∫ x in Ioi 0,piece k x

theorem series : HasSum mass (∫ x in Ioi 0,loss x) ∧ ∀ k : ℕ,0≤ mass k ∧ mass k≤1/(2*(u k)^2) := by
  have hc (k : ℕ) : ContinuousOn (piece k) (Ioi 0) := by
    intro x hx
    have hr := regular (show 0<x from hx)
    have hr' := regular (mul_pos (pos k) (show 0<x from hx))
    apply ContinuousAt.continuousWithinAt
    unfold piece;exact ((continuousAt_const.div continuousAt_id (ne_of_gt hx)).sub hr).mul
      (hr'.comp (continuousAt_const.mul continuousAt_id))
  have hmeas (k : ℕ) := (hc k).aestronglyMeasurable (μ:=volume) measurableSet_Ioi
  have hle (k : ℕ) : ∀ᵐ x ∂volume.restrict (Ioi 0),‖piece k x‖≤ major k x := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (compare k hx).1];exact (compare k hx).2
  have hi (k : ℕ) : IntegrableOn (piece k) (Ioi 0) := (major_int k).1.mono' (hmeas k) (hle k)
  have hM : HasSum (fun k : ℕ => 1/(2*(u k)^2)) (π^2/16) := by
    have hh := odd_reciprocal_square.mul_left (1/2)
    rw [show (1/2:ℝ)*(π^2/8)=π^2/16 by ring] at hh
    exact hh.congr_fun (fun k => by dsimp [u];rw [one_div, mul_inv_rev];ring)
  have hh (k : ℕ) : (∫ x in Ioi 0,‖piece k x‖)≤1/(2*(u k)^2) := by
    rw [←(major_int k).2]
    exact integral_mono_ae (hi k).norm (major_int k).1 (hle k)
  have hs : Summable (fun k : ℕ => ∫ x in Ioi 0,‖piece k x‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hh hM.summable
  have hsum := hasSum_integral_of_summable_integral_norm hi hs
  have he : loss=(fun x => ∑' k : ℕ,piece k x) := by
    funext x;unfold loss multiple piece u;rw [tsum_mul_left]
  rw [he];refine ⟨hsum,?_⟩
  intro k
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun x hx => (compare k hx).1),?_⟩
  exact (integral_mono_ae (hi k) (hi k).norm (ae_of_all _ (fun x => le_abs_self (piece k x)))).trans (hh k)

theorem total : (∫ x in Ioi 0,loss x)≤π^2/16 := by
  obtain ⟨H,h⟩ := series
  have hM : HasSum (fun k : ℕ => 1/(2*(u k)^2)) (π^2/16) := by
    have hh := odd_reciprocal_square.mul_left (1/2)
    rw [show (1/2:ℝ)*(π^2/8)=π^2/16 by ring] at hh
    exact hh.congr_fun (fun k => by dsimp [u];rw [one_div, mul_inv_rev];ring)
  rw [←H.tsum_eq,←hM.tsum_eq]
  exact H.summable.tsum_le_tsum (fun k => (h k).2) hM.summable

theorem cutoff {N : ℕ} (hN : 0<N) :
    0≤(∫ x in Ioi 0,loss x)-∑ k∈range N,mass k ∧
    (∫ x in Ioi 0,loss x)-∑ k∈range N,mass k≤1/(8*(N:ℝ)) := by
  obtain ⟨H,h⟩ := series
  refine ⟨sub_nonneg.mpr (by rw [←H.tsum_eq];exact H.summable.sum_le_tsum _ (fun k _ => (h k).1)),?_⟩
  apply le_of_tendsto (H.tendsto_sum_nat.sub_const _)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add,add_sub_cancel_left]
  let phi := fun i : ℕ => 1/(8*((N+i:ℕ):ℝ))
  have step (i : ℕ) (_ : i∈range m) : mass (N+i)≤phi i-phi (i+1) := by
    apply (h _).2.trans
    have hv : 0<((N+i:ℕ):ℝ) := by exact_mod_cast (show 0<N+i by omega)
    dsimp [phi,u]
    rw [show N+(i+1)=(N+i)+1 by omega,Nat.cast_add_one]
    field_simp
    <;> nlinarith only [hv]
  have hs := sum_le_sum step
  rw [sum_range_sub'] at hs
  have hz : 0≤phi m := by dsimp [phi];positivity
  simpa [phi] using hs.trans (sub_le_self _ hz)

#print axioms cutoff

#print axioms total
end
end Arxiv.«2501.03234».ThetaOuterCotangentMass
