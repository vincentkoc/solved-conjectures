import ArctanNarrowPoles
import ArctanRothWindows

/-! Every fixed step eventually misses a point of the three-term logarithmic progression. -/
noncomputable section
open Real Filter Asymptotics
open scoped Topology
namespace Arxiv.«2607.05739».PhaseDeterminant

theorem scale_shift (k d : ℕ) : scale ((k+d:ℕ):ℤ)=Real.exp ((d:ℝ)*(Real.pi/2))*scale (k:ℤ) := by
  unfold scale
  rw [←Real.exp_add]
  push_cast
  congr 1
  ring

theorem integer_expansion (j : ℕ) :
    ((2*(row j:ℤ)+1:ℤ):ℝ)=expansion (scale j) 2 (-5/12) (poleCubic j) := by
  have p : scale j≠0 := (Real.exp_pos _).ne'
  unfold expansion poleCubic
  push_cast
  field_simp
  ring

theorem no_recurring_progression (d : ℕ) (hd : 0<d) :
    ∀ᶠ j : ℕ in atTop,¬(nearGrid j ∧ nearGrid (j+d) ∧ nearGrid (j+2*d)) := by
  by_contra frequent
  -- An infinite family of triples gives a sequence on which all three cubic limits hold.
  have hf : ∃ᶠ j : ℕ in atTop, nearGrid j ∧ nearGrid (j+d) ∧ nearGrid (j+2*d) := by
    simpa only [Filter.Frequently,not_not] using frequent
  obtain ⟨J,strict,hit⟩ := extraction_of_frequently_atTop hf
  let y := fun k => scale (J k)
  let g := Real.exp ((d:ℝ)*(Real.pi/2))
  have hg : 1<g := Real.one_lt_exp_iff.mpr (by positivity)
  have hJ := strict.tendsto_atTop
  have h₁ : Tendsto (fun k => J k+d) atTop atTop := tendsto_atTop.mpr (fun A => (hJ.eventually_ge_atTop A).mono fun k hk => by omega)
  have h₂ : Tendsto (fun k => J k+2*d) atTop atTop := tendsto_atTop.mpr (fun A => (hJ.eventually_ge_atTop A).mono fun k hk => by omega)
  have hy : Tendsto y atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    simp only [Int.cast_natCast]
    exact ((tendsto_natCast_atTop_atTop.comp hJ).atTop_mul_const (by positivity : 0<Real.pi/2)).atTop_add
      (tendsto_const_nhds (x := -phaseConstant))
  have a := poleCubic_limit hJ fun k => (hit k).1
  have b := poleCubic_limit h₁ fun k => (hit k).2.1
  have c := poleCubic_limit h₂ fun k => (hit k).2.2
  obtain ⟨k,hk⟩ := (no_integer_triples (a:=2) (b:=-5/12) hg (by norm_num) (by norm_num : (0:ℝ)<13/192)
    y _ _ _ hy a b c).exists
  apply hk
  refine ⟨2*(row (J k):ℤ)+1,2*(row (J k+d:ℕ):ℤ)+1,2*(row (J k+2*d:ℕ):ℤ)+1,
    integer_expansion _,?_,?_⟩
  · simpa only [y,g,←scale_shift] using integer_expansion (J k+d)
  · have twice : scale ((J k+2*d:ℕ):ℤ)=g^2*y k := by
      rw [show J k+2*d=J k+d+d by omega,scale_shift,scale_shift]
      dsimp only [g,y]
      ring
    simpa only [twice] using integer_expansion (J k+2*d)

theorem phase_count : (fun N : ℕ => (prefixCount {j | nearGrid j} N:ℝ)) =o[atTop] (fun N : ℕ => (N:ℝ)) :=
  zero_density no_recurring_progression

end Arxiv.«2607.05739».PhaseDeterminant
end

/- Transfer a sublinear count on the logarithmic grid to the integer values of the source quotient. -/
noncomputable section
open scoped Topology Classical
open Real Finset Filter Asymptotics
namespace Arxiv.«2607.05739».PhaseDeterminant

def indexCutoff (N : ℕ) := ⌈2*Real.log N⌉₊+1

theorem indexCutoff_tends : Tendsto indexCutoff atTop atTop := by
  have H := tendsto_nat_ceil_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0:ℝ)<2))
  apply tendsto_atTop.mpr
  intro a
  exact (H.eventually_ge_atTop a).mono (fun k hk => by change a≤⌈2*Real.log (k:ℝ)⌉₊+1;exact hk.trans (Nat.le_succ _))

theorem indexCutoff_bound : ∀ᶠ N : ℕ in atTop, (indexCutoff N:ℝ)≤4*Real.log N ∧
    ∀ j : ℕ, row j≤N → j < indexCutoff N := by
  have logInf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [logInf.eventually_ge_atTop (Real.log 2+|phaseConstant|),
    logInf.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with N hconst hlog hN
  simp only [Function.comp_apply] at hconst hlog
  have n1 : (1:ℝ)≤N := by exact_mod_cast hN
  constructor
  · have H := Nat.ceil_lt_add_one (by linarith : 0≤2*Real.log N)
    simp only [indexCutoff,Nat.cast_add,Nat.cast_one]
    linarith
  · intro j h
    have sy : scale j<(N:ℝ)+1 := by
      have r := Nat.lt_floor_add_one (scale (j:ℤ))
      have rh : (row j:ℝ)≤(N:ℝ) := by exact_mod_cast h
      exact r.trans_le (by change (row j:ℝ)+1≤(N:ℝ)+1;linarith)
    have logy := Real.log_lt_log (Real.exp_pos _) sy
    simp only [Real.log_exp,Int.cast_natCast] at logy
    have upper : Real.log ((N:ℝ)+1)≤Real.log 2+Real.log N := by
      rw [←Real.log_mul (by norm_num) (by positivity : (N:ℝ)≠0)]
      exact Real.log_le_log (by positivity) (by linarith)
    have one : 1≤Real.pi/2 := by linarith only [Real.pi_gt_three]
    have jle : (j:ℝ)≤2*Real.log N := by
      nlinarith only [logy,upper,hconst,le_abs_self phaseConstant,
        mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) j)]
    have : j≤⌈2*Real.log N⌉₊ := by exact_mod_cast jle.trans (Nat.le_ceil _)
    exact Nat.lt_succ_of_le this

def exceptionalCount (N : ℕ) := ((Icc 5 N).filter IsIntegerValue).card

theorem count_comparison (placement : Placement) : ∃ C : ℕ,∀ᶠ N in atTop,
    exceptionalCount N ≤ C+prefixCount {j | nearGrid j} (indexCutoff N) := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp placement
  refine ⟨C,?_⟩
  filter_upwards [indexCutoff_bound] with N hN
  let G := (range (indexCutoff N)).filter nearGrid
  have incl : (Icc 5 N).filter IsIntegerValue ⊆ range C ∪ G.image (fun j : ℕ => row (j:ℤ)) := by
    intro n hn
    have h := mem_filter.mp hn
    by_cases small : n<C
    · exact mem_union_left _ (mem_range.mpr small)
    · obtain ⟨j,r,p⟩ := hC n (by omega) h.2
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hN.2 j (r ▸ (mem_Icc.mp h.1).2)),p⟩,r⟩)
  exact (card_le_card incl).trans (((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)).trans_eq (by simp [G,prefixCount]))

theorem physical_count_of_phase (placement : Placement)
    (sparse : (fun k : ℕ => (prefixCount {j | nearGrid j} k : ℝ)) =o[atTop] (fun k : ℕ => (k:ℝ))) :
    (fun N : ℕ => (exceptionalCount N:ℝ)) =o[atTop] (fun N : ℕ => Real.log N) := by
  obtain ⟨C,hC⟩ := count_comparison placement
  have logInf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  rw [isLittleO_iff]
  intro ε hε
  have S := indexCutoff_tends.eventually (sparse.bound (show 0<ε/8 by linarith))
  have C0 := logInf.eventually_ge_atTop ((C:ℝ)/(ε/2))
  filter_upwards [hC,S,C0,indexCutoff_bound,logInf.eventually_ge_atTop 0] with N h s c k lp
  simp only [Function.comp_apply] at c lp
  simp only [Real.norm_natCast] at s ⊢
  rw [Real.norm_eq_abs,abs_of_nonneg lp]
  have cond : (C:ℝ)≤Real.log N*(ε/2) := (div_le_iff₀ (by linarith)).mp c
  have count : (exceptionalCount N:ℝ)≤(C:ℝ)+prefixCount {j | nearGrid j} (indexCutoff N) := by exact_mod_cast h
  nlinarith only [count,cond,s,mul_le_mul_of_nonneg_left k.1 (show 0≤ε/8 by linarith)]

end Arxiv.«2607.05739».PhaseDeterminant
end

/- Arithmetic progression obstruction for integer values of the original tangent sum. -/
noncomputable section
open Filter Asymptotics Finset
namespace Arxiv.«2607.05739».PhaseDeterminant

#check (@Arxiv.«2607.05739».tan_arctan_sum_not_integer : ∀ n : ℕ,5≤n → ¬IsIntegerValue n)

/-- The known phase placement gives a little-o improvement in the count of integral Gaussian quotients. -/
theorem original_count (placement : Placement) :
    (fun N : ℕ => (exceptionalCount N:ℝ)) =o[atTop] (fun N : ℕ => Real.log N) :=
  physical_count_of_phase placement phase_count

theorem count_eq_zero_iff_source :
    (∀ N : ℕ,exceptionalCount N = 0) ↔ (∀ n : ℕ,5≤n → ¬IsIntegerValue n) := by
  constructor
  · intro h n hn hi
    have mem : n∈(Icc 5 n).filter IsIntegerValue := mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,le_rfl⟩,hi⟩
    have empty := card_eq_zero.mp (h n)
    simpa [empty] using mem
  · intro h N
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact h n (mem_Icc.mp (mem_filter.mp hn).1).1 (mem_filter.mp hn).2

end Arxiv.«2607.05739».PhaseDeterminant
end

#print axioms Arxiv.«2607.05739».PhaseDeterminant.scale_shift
#print axioms Arxiv.«2607.05739».PhaseDeterminant.integer_expansion
#print axioms Arxiv.«2607.05739».PhaseDeterminant.no_recurring_progression
#print axioms Arxiv.«2607.05739».PhaseDeterminant.phase_count
#print axioms Arxiv.«2607.05739».PhaseDeterminant.indexCutoff_tends
#print axioms Arxiv.«2607.05739».PhaseDeterminant.indexCutoff_bound
#print axioms Arxiv.«2607.05739».PhaseDeterminant.count_comparison
#print axioms Arxiv.«2607.05739».PhaseDeterminant.physical_count_of_phase
#print axioms Arxiv.«2607.05739».PhaseDeterminant.original_count
#print axioms Arxiv.«2607.05739».PhaseDeterminant.count_eq_zero_iff_source
