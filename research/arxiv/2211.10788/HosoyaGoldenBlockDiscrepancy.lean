import HosoyaReducedGridPermutation
import HosoyaGoldenGridFloorSum

/-! A complete block near a reduced rational step has constant interval discrepancy. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset

noncomputable def floorInterval (u v t : ℝ) : ℤ := ⌊v+t⌋-⌊u+t⌋

theorem rational_interval_count (r : ℚ) (u v : ℝ) :
    ∑ i∈range r.den,floorInterval u v ((r:ℝ)*i)=⌊(r.den:ℝ)*v⌋-⌊(r.den:ℝ)*u⌋ := by
  have per (x : ℝ) (k : ℤ) : floorInterval u v (x+k)=floorInterval u v x := by
    simp only [floorInterval,←add_assoc,Int.floor_add_intCast]
    omega
  rw [reduced_grid_sum r _ per]
  simp only [floorInterval,sum_sub_distrib,equally_spaced_floor_sum r.pos]

theorem full_block_discrepancy {x : ℝ} (r : ℚ)
    (close : ∀ i : ℕ,i≤r.den → |x*i-(r:ℝ)*i| ≤1/(r.den:ℝ)) (u v : ℝ) :
    |((∑ i∈range r.den,floorInterval u v (x*i):ℤ):ℝ)-(r.den:ℝ)*(v-u)| ≤3 := by
  let δ := 1/(r.den:ℝ)
  have pos : (0:ℝ)<r.den := by exact_mod_cast r.pos
  have scale : (r.den:ℝ)*δ=1 := by dsimp [δ];field_simp
  have pair (i : ℕ) (hi : i∈range r.den) :
      floorInterval (u+δ) (v-δ) ((r:ℝ)*i)≤floorInterval u v (x*i) ∧
      floorInterval u v (x*i)≤floorInterval (u-δ) (v+δ) ((r:ℝ)*i) := by
    have h := abs_le.mp (close i (mem_range.mp hi).le)
    change -δ≤x*i-(r:ℝ)*i ∧ x*i-(r:ℝ)*i≤δ at h
    have av := Int.floor_mono (show v-δ+(r:ℝ)*i≤v+x*i by linarith)
    have au := Int.floor_mono (show u+x*i≤u+δ+(r:ℝ)*i by linarith)
    have bv := Int.floor_mono (show v+x*i≤v+δ+(r:ℝ)*i by linarith)
    have bu := Int.floor_mono (show u-δ+(r:ℝ)*i≤u+x*i by linarith)
    exact ⟨sub_le_sub av au,sub_le_sub bv bu⟩
  have lo := sum_le_sum (fun i hi => (pair i hi).1)
  have hi := sum_le_sum (fun i hi => (pair i hi).2)
  rw [rational_interval_count] at lo hi
  have lt : (⌊(r.den:ℝ)*(v-δ)⌋:ℝ)-⌊(r.den:ℝ)*(u+δ)⌋≤
      ((∑ i∈range r.den,floorInterval u v (x*i):ℤ):ℝ) := by exact_mod_cast lo
  have gt : ((∑ i∈range r.den,floorInterval u v (x*i):ℤ):ℝ)≤
      (⌊(r.den:ℝ)*(v+δ)⌋:ℝ)-⌊(r.den:ℝ)*(u-δ)⌋ := by exact_mod_cast hi
  apply abs_le.mpr
  constructor
  · nlinarith only [scale,lt,Int.lt_floor_add_one ((r.den:ℝ)*(v-δ)),Int.floor_le ((r.den:ℝ)*(u+δ))]
  · nlinarith only [scale,gt,Int.floor_le ((r.den:ℝ)*(v+δ)),Int.lt_floor_add_one ((r.den:ℝ)*(u-δ))]

#print axioms rational_interval_count
#print axioms full_block_discrepancy
end Arxiv.«2211.10788».PrimeRotation
