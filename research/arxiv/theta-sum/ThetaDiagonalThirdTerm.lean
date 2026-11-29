import ThetaDiagonalDefectBounds
import ThetaImproperMidpoints
import ThetaDiagonalAffineSeries

/-! The third term of the exact divisible contribution, including its convergent integral. -/
namespace Arxiv.«2501.03234».ThetaDiagonalThirdTerm
open Filter Set Finset Real MeasureTheory ThetaDiagonalProfile ThetaDivisibleDiagonal ThetaDiagonalConstant
open ThetaDiagonalAffineSeries ThetaDiagonalFiniteModel ThetaDiagonalLogTail
open scoped Topology
noncomputable section

def nextConstant := ∫ x in Ici 0,defect x
def coefficient := 8/π^2*constant c

theorem sampling {p : ℕ} (hp : 1<p) : HasSum (fun k : ℕ =>
    2/(p:ℝ)*defect ((2*(k:ℝ)+1)/p)) (divisibleDiagonal p-(p:ℝ)*log p/2-coefficient*p) := by
  have hp₀ : 0<p := by omega
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp₀
  let x := fun k : ℕ => (2*(k:ℝ)+1)/p
  have hP : HasSum (fun k : ℕ => 2/(p:ℝ)*profile (x k)) (divisibleDiagonal p) := by
    have hS : HasSum (fun k : ℕ => profile (x k)) (∑ k∈range (p/2),profile (x k)) := by
      apply hasSum_sum_of_ne_finset_zero;intro k hk
      have h : p≤2*k+1 := by simp only [Finset.mem_range,not_lt] at hk;omega
      have hx : 1≤x k := (one_le_div hp').mpr (by exact_mod_cast h)
      rw [profile,vanishes hx,zero_mul]
    have he : ∑ k∈range (p/2),profile (x k)=∑ k∈range (p/2),ThetaCotangentTriangle.weight p (2*k+1)*∑ j∈range (multiplierCount p (2*k+1)),ThetaCotangentTriangle.weight p ((2*k+1)*(2*j+1)) := by
      apply sum_congr rfl;intro k hk
      have h := profile_at (p:=p) (u:=2*k+1) (by omega) (by have := Finset.mem_range.mp hk;omega)
      push_cast at h;exact h
    rw [he] at hS;exact hS.mul_left _
  have hM : HasSum (fun k : ℕ => 2/(p:ℝ)*model (x k)) ((p:ℝ)*log p/2+coefficient*p) := by
    have h := (ThetaDiagonalAffineSeries.total (p:=p) c).mul_left (8*(p:ℝ)/π^2)
    have he : 8*(p:ℝ)/π^2*(π^2/16*log p+constant c)=(p:ℝ)*log p/2+coefficient*p := by
      dsimp [coefficient];field_simp;ring
    rw [he] at h
    apply h.congr_fun;intro k
    have hk : 0<odds k := by dsimp [odds];positivity
    symm
    change 8*(p:ℝ)/π^2*g p c k=2/(p:ℝ)*model (odds k/p)
    dsimp [g,w,model]
    rw [log_div hk.ne' hp'.ne']
    field_simp <;> ring
  have h := hP.sub hM
  rw [sub_add_eq_sub_sub] at h
  apply h.congr_fun;intro k
  symm
  change 2/(p:ℝ)*profile (x k)-2/p*model (x k)=2/p*(profile (x k)-model (x k))
  ring

theorem raw : Tendsto (fun p : ℕ => divisibleDiagonal p-(p:ℝ)*log p/2-coefficient*p)
    atTop (𝓝 nextConstant) := by
  obtain ⟨A,hA,H⟩ := ThetaDiagonalDefectBounds.sampled
  have h := ThetaImproperMidpoints.original hA.le (fun _ hx => continuous_defect hx) (fun p k hp => by
    have h := H p (2*k+1) hp (by omega)
    push_cast at h
    exact h)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with p hp
  exact (sampling hp).tsum_eq

theorem coefficient_eq : coefficient=diagonalConstant := by
  have h := raw.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := h.add_const coefficient
  rw [zero_add] at hh
  apply tendsto_nhds_unique _ diagonal_second_order
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
  change (divisibleDiagonal p-p*log (p:ℝ)/2-coefficient*p)/p+coefficient=divisibleDiagonal p/p-log (p:ℝ)/2
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  field_simp;ring

theorem original : Tendsto (fun p : ℕ => divisibleDiagonal p-(p:ℝ)*log p/2-diagonalConstant*p)
    atTop (𝓝 nextConstant) := by simpa only [coefficient_eq] using raw

#print axioms sampling
#print axioms original
end
end Arxiv.«2501.03234».ThetaDiagonalThirdTerm
