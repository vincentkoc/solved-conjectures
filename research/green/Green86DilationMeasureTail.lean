import Green86LacunaryDilations
import Green86DilationParameterMesh

/-! A quantitative Lebesgue measure bound for excessive occupancy in
any sliding interval of length reciprocal to the number of frequencies. -/

namespace Green86DilationMeasureTail

open MeasureTheory Finset Green86DilationThresholds Green86LacunaryGridMoment
  Green86LacunaryDilations Green86OccupancyTails Green86DilationIntervalTransfer
  Green86DilationParameterMesh

def exceptional (A : Finset ℕ) (T : ℕ) : Set ℝ :=
  {θ ∈ Set.Ico 0 1 | ∃ t : ℝ, T < Green86.numInInterval (integers A) θ t}

theorem mesh_volume (D : Finset ℕ) {M : ℕ} (hM : 0 < M) :
    volume (⋃ x ∈ D, Set.Ico ((x:ℝ)/M) (((x:ℝ)+1)/M)) ≤
      ENNReal.ofReal ((D.card:ℝ)/M) := by
  have pos : 0 < (M:ℝ) := by exact_mod_cast hM
  apply (measure_biUnion_finset_le D _).trans
  calc
    _ = ∑ _ ∈ D, ENNReal.ofReal (1/(M:ℝ)) := by
      apply sum_congr rfl
      intro x hx
      rw [Real.volume_Ico,show ((x:ℝ)+1)/M-x/M=1/M by ring]
    _ = ENNReal.ofReal ((D.card:ℝ)/M) := by
      rw [sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul,
        show (D.card:ℝ)/M=(D.card:ℝ)*(M:ℝ)⁻¹ by ring,ENNReal.ofReal_mul (by positivity)]
      simp
    _ ≤ _ := le_rfl

theorem tail_bound {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) (hne : A.Nonempty)
    {L : ℕ} (hL : 0 < L) (h : overlap A L) (s : ℕ) :
    volume (exceptional A (2*steps L s)) ≤ ENNReal.ofReal (2*A.card/(2:ℝ)^s) := by
  let M := A.card*common A
  let D := (grid A).filter (fun x => ∃ j ∈ range A.card, steps L s ≤ load (family A j) A x)
  have hM : 0 < M := Nat.mul_pos (card_pos.mpr hne) (common_pos hp)
  have inc : exceptional A (2*steps L s) ⊆
      ⋃ x ∈ D, Set.Ico ((x:ℝ)/M) (((x:ℝ)+1)/M) := by
    rintro θ ⟨⟨lo,hi⟩,t,gt⟩
    let x := index A θ
    have hx : x∈grid A := in_grid hp hne lo hi
    have mem : x∈D := by
      apply mem_filter.mpr
      refine ⟨hx,?_⟩
      by_contra! allLow
      have upper := sliding hp hne hx (code hp lo) t (steps L s)
        (fun j hj => (allLow j hj).le)
      omega
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨mem,inside hp hne lo⟩⟩
  apply (measure_mono inc).trans ((mesh_volume D hM).trans (ENNReal.ofReal_le_ofReal ?_))
  have mass := grid_tail hp hL h s
  change (D.card:ℝ)*(2:ℝ)^s ≤ 2*A.card*(grid A).card at mass
  have grid_size : (grid A).card=M := card_range _
  rw [grid_size] at mass
  exact (div_le_div_iff₀ (by exact_mod_cast hM : (0:ℝ)<M) (by positivity)).mpr mass

end Green86DilationMeasureTail

#print axioms Green86DilationMeasureTail.exceptional
#print axioms Green86DilationMeasureTail.mesh_volume
#print axioms Green86DilationMeasureTail.tail_bound
