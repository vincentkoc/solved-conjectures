import Green42WindowShiftDegrees

/-! The four equal bins have three constant pieces. At one bin of lag the
first variation attains the centered degree bound. -/

open Finset Filter Green42WindowShiftDegrees
open scoped Topology

namespace Green42ThreeStepSharpness

def bin (e : ℝ) (i : ℕ) : ℝ := 1+e*direction i

def energy (e : ℝ) : ℝ := ∑ i ∈ range 4, (bin e i)^2

def total (e : ℝ) : ℝ := ∑ i ∈ range 4, bin e i

def shifted (e : ℝ) : ℝ := ∑ i ∈ range 3, bin e i*bin e (i+1)

theorem values (e : ℝ) : total e = 4 ∧ energy e = 4*(1+e^2) ∧ shifted e = 3+2*e-e^2 := by
  simp [total,energy,shifted,bin,direction,sum_range_succ]
  refine ⟨?_,?_,?_⟩ <;> ring

noncomputable def deficit (e : ℝ) : ℝ := 1-(total e)^2/(4*energy e)

noncomputable def deviation (e : ℝ) : ℝ := shifted e/energy e - 3/4

theorem deficit_exact (e : ℝ) : deficit e = e^2/(1+e^2) := by
  obtain ⟨a,b,c⟩ := values e
  rw [deficit,a,b]
  have h : 0<1+e^2 := by positivity
  field_simp
  ring

theorem deviation_exact (e : ℝ) : deviation e = (e/2-e^2)/(1+e^2) := by
  obtain ⟨a,b,c⟩ := values e
  rw [deviation,b,c]
  have h : 0<1+e^2 := by positivity
  field_simp
  ring

theorem scaled (e : ℝ) (he : 0<e) : deviation e / Real.sqrt (deficit e) =
    (1/2-e)/Real.sqrt (1+e^2) := by
  rw [deviation_exact,deficit_exact,Real.sqrt_div (sq_nonneg e),Real.sqrt_sq he.le]
  have hp : 0 < 1+e^2 := by positivity
  have hs := Real.sq_sqrt hp.le
  have hr := Real.sqrt_pos.2 hp
  field_simp
  nlinarith [congrArg (fun t : ℝ => e*t) hs,congrArg (fun t : ℝ => e^2*t) hs]

theorem sharp_limit :
    Tendsto (fun e : ℝ => deviation e / Real.sqrt (deficit e)) (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
  have h : ContinuousAt (fun e : ℝ => (1/2-e)/Real.sqrt (1+e^2)) 0 := by fun_prop (disch := norm_num)
  have t := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  apply Filter.Tendsto.congr' (f₁:=fun e : ℝ => (1/2-e)/Real.sqrt (1+e^2))
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (scaled e he).symm
  · simpa using t

end Green42ThreeStepSharpness
