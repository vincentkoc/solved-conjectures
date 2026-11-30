import Green51ThinningEndpointCounts

/-! # Simultaneous approximation of every intermediate sumset density -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

noncomputable def spectrum_failures (n s t : ℕ) (l u ε : ℝ) :=
  (slice n s).filter fun A => ∃ z : ℝ, l≤z ∧ z≤u ∧ ∀ B⊆A,B.card=t →
    ε≤|((B+B).card:ℝ)/(2:ℝ)^n-z|

theorem normalized_mesh {n t : ℕ} {P A B : Finset (Cube n)} (a : A⊆P) (b : B⊆P)
    (sa : A.card=t) (sb : B.card=t) {z ε : ℝ} (ep : 0<ε)
    (lo : ((A+A).card:ℝ)/(2:ℝ)^n<z+ε) (hi : z-ε<((B+B).card:ℝ)/(2:ℝ)^n)
    (step : (t:ℝ)/(2:ℝ)^n<ε) :
    ∃ C⊆P,C.card=t ∧ |((C+C).card:ℝ)/(2:ℝ)^n-z|<ε := by
  let N := (2:ℝ)^n
  have np : 0<N := by dsimp [N];positivity
  by_cases left : z≤((A+A).card:ℝ)/N
  · exact ⟨A,a,sa,abs_lt.mpr ⟨by change _<((A+A).card:ℝ)/N-z;linarith,by change ((A+A).card:ℝ)/N-z<ε;change _/N<_ at lo;linarith⟩⟩
  by_cases right : ((B+B).card:ℝ)/N≤z
  · refine ⟨B,b,sb,abs_lt.mpr ⟨?_,?_⟩⟩ <;> change _<_
    · change z-ε<((B+B).card:ℝ)/N at hi;linarith
    · change ((B+B).card:ℝ)/N-z<ε;linarith
  obtain ⟨C,c,cs,l,u⟩ := spectrum_mesh a b sa sb ((div_le_iff₀ np).mp (le_of_not_ge left))
    ((le_div_iff₀ np).mp (le_of_not_ge right))
  refine ⟨C,c,cs,abs_lt.mpr ⟨?_,?_⟩⟩
  · have x := (le_div_iff₀ np).mpr l
    change -ε<((C+C).card:ℝ)/N-z
    linarith
  · have x := div_le_div_of_nonneg_right u np.le
    rw [add_div,mul_div_cancel_right₀ _ np.ne'] at x
    change (t:ℝ)/N<ε at step
    change ((C+C).card:ℝ)/N-z<ε
    linarith

theorem good_endpoints {d r s t : ℕ} {P : Finset (Cube (d+r))} {mu nu ε : ℝ} (ep : 0<ε)
    (mem : P∈slice (d+r) s) (no : P∉absent_cell d r s t mu ε ∪ absent_sample (d+r) s t nu ε) :
    ∃ A⊆P, A.card=t ∧ ((A+A).card:ℝ)/(2:ℝ)^(d+r)<(1-exp (-mu))/(2:ℝ)^r+ε ∧
      ∃ B⊆P,B.card=t ∧ (1-exp (-nu))-ε<((B+B).card:ℝ)/(2:ℝ)^(d+r) := by
  classical
  have ac : P∉absent_cell d r s t mu ε := fun h => no (mem_union_left _ h)
  have as' : P∉absent_sample (d+r) s t nu ε := fun h => no (mem_union_right _ h)
  have getC : ¬(∀ A⊆P,A.card=t → ε≤|((A+A).card:ℝ)/(2:ℝ)^d-(1-exp (-mu))|) := fun h => ac (mem_filter.mpr ⟨mem,h⟩)
  have getS : ¬(∀ B⊆P,B.card=t → ε≤|((B+B).card:ℝ)/(2:ℝ)^(d+r)-(1-exp (-nu))|) := fun h => as' (mem_filter.mpr ⟨mem,h⟩)
  push_neg at getC getS
  obtain ⟨A,ap,at',ad⟩ := getC
  obtain ⟨B,bp,bt,bd⟩ := getS
  have k : (1:ℝ)≤2^r := one_le_pow₀ (by norm_num)
  have scaled := div_lt_div_of_pos_right (abs_lt.mp ad).2 (show 0<(2:ℝ)^r by positivity)
  rw [sub_div,div_div,←pow_add] at scaled
  have short : ε/(2:ℝ)^r≤ε := div_le_self ep.le k
  exact ⟨A,ap,at',by linarith,B,bp,bt,by linarith only [(abs_lt.mp bd).1]⟩

theorem spectrum_subset (d r s t : ℕ) (mu nu ε : ℝ) (ep : 0<ε) (step : (t:ℝ)/(2:ℝ)^(d+r)<ε) :
    spectrum_failures (d+r) s t ((1-exp (-mu))/(2:ℝ)^r) (1-exp (-nu)) ε ⊆
      absent_cell d r s t mu ε ∪ absent_sample (d+r) s t nu ε := by
  classical
  intro P bad
  obtain ⟨mem,z,l,u,all⟩ := mem_filter.mp bad
  by_contra no
  obtain ⟨A,ap,at',lo,B,bp,bt,hi⟩ := good_endpoints ep mem no
  have first : ((A+A).card:ℝ)/(2:ℝ)^(d+r)<z+ε := by linarith
  have last : z-ε<((B+B).card:ℝ)/(2:ℝ)^(d+r) := by linarith
  obtain ⟨C,cp,ct,v⟩ := normalized_mesh ap bp at' bt ep first last step
  exact (not_le.mpr v) (all C cp ct)

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.spectrum_failures
#print axioms Green51ThinnedSumsetInterval.normalized_mesh
#print axioms Green51ThinnedSumsetInterval.good_endpoints
#print axioms Green51ThinnedSumsetInterval.spectrum_subset
