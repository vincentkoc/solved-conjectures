import ThetaDiagonalProfile

/-! Dilation identity for the full and odd cotangent profiles. -/
namespace Arxiv.«2501.03234».ThetaAllMultiplesProfile
open Set Real Filter Finset ThetaDiagonalProfile ThetaDiagonalFiniteModel
open scoped Topology
noncomputable section

def allRows (x : ℝ) := ∑' n : ℕ,kernel (((n:ℝ)+1)*x)
def L := 2/π
def fullMain (x : ℝ) := L^2/x^2*(eulerMascheroniConstant+log L-log x)
def error (x : ℝ) := L/x*allRows x-fullMain x

theorem hasSum_full {x : ℝ} (hx : 0<x) {N : ℕ} (hN : 1≤((N:ℝ)+1)*x) :
    HasSum (fun n : ℕ => kernel (((n:ℝ)+1)*x)) (∑ n∈range N,kernel (((n:ℝ)+1)*x)) := by
  apply hasSum_sum_of_ne_finset_zero;intro n hn
  have h : (N:ℝ)≤n := by exact_mod_cast (by simpa using hn : N≤n)
  exact vanishes (hN.trans (mul_le_mul_of_nonneg_right (by linarith) hx.le))

theorem expansion (x : ℝ) (hx : 0<x) : allRows x=multiple x+allRows (2*x) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/x)
  rw [div_lt_iff₀ hx] at hN
  have h := (hasSum_full hx (N:=N) (by nlinarith only [hN,hx])).summable
  let f := fun n : ℕ => kernel (((n:ℝ)+1)*x)
  change Summable f at h
  have he : Summable (fun n : ℕ => f (2*n)) := h.comp_injective (by intro i j hij;omega)
  have ho : Summable (fun n : ℕ => f (2*n+1)) := h.comp_injective (by intro i j hij;change 2*i+1=2*j+1 at hij;omega)
  have ht := (he.hasSum.even_add_odd ho.hasSum).tsum_eq
  change allRows x=_ at ht
  rw [ht];congr 1
  · apply tsum_congr;intro n;dsimp [f];push_cast;rfl
  · apply tsum_congr;intro n;dsimp [f];push_cast;congr 1;ring

theorem continuous_full {x : ℝ} (hx : 0<x) : ContinuousAt allRows x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/x)
  rw [div_lt_iff₀ hx] at hN
  have he : allRows =ᶠ[𝓝 x] (fun z => ∑ n∈range N,kernel (((n:ℝ)+1)*z)) := by
    filter_upwards [lt_mem_nhds (show x/2<x by linarith)] with z hz
    have H : 1≤((N:ℝ)+1)*(x/2) := by nlinarith only [hN,hx]
    exact (hasSum_full (by linarith : 0<z) (H.trans (mul_le_mul_of_nonneg_left hz.le (by positivity)))).tsum_eq
  apply (continuousAt_congr he).2
  apply tendsto_finsetSum (range N);intro n _
  exact (regular (x:=((n:ℝ)+1)*x) (by positivity)).tendsto.comp
    ((continuousAt_const (y:=((n:ℝ)+1))).mul continuousAt_id).tendsto

theorem identity {x : ℝ} (hx : 0<x) :
    defect x=(kernel x-L/x)*multiple x+(error x-2*error (2*x)) := by
  have he := expansion x hx
  have hL : 0<L := by dsimp [L];positivity
  have hM : fullMain x-2*fullMain (2*x)=model x := by
    dsimp [fullMain,model,c,L]
    rw [log_mul (by norm_num) hx.ne']
    field_simp <;> ring
  dsimp [defect,profile,error]
  rw [←hM,he]
  field_simp <;> ring

#print axioms expansion
#print axioms identity
end
end Arxiv.«2501.03234».ThetaAllMultiplesProfile
