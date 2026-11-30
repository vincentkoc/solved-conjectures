import Green51PhysicalSumsetEdges
import Green51MatchingProfiles

/-! # Exact finite density and deviations for every cut in the sumset graph -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51PopularLayers Green51SlicePoissonHistogram
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def miss_fraction (n s : ℕ) : ℝ :=
  (((2^n/2).choose s*2^s:ℕ):ℝ)/((2^n).choose s:ℝ)

theorem exact_missing {n s : ℕ} (a : Cube n) (nz : a≠0) (large : 2≤ s) :
    point_probability n s a 0=miss_fraction n s := by
  classical
  have eq : (Ω n s).filter (fun A => (representatives A a).card/2=0)=Green51MatchingProfiles.slice a s := by
    ext A
    simp only [Green51UniformSliceSpectrum.slice,Green51MatchingProfiles.slice,mem_filter,mem_powersetCard,
      subset_univ,true_and,mem_univ]
    constructor
    · rintro ⟨sz,h⟩
      exact ⟨(zero_iff A (large.trans_eq sz.symm) a).mp h,sz⟩
    · rintro ⟨h,sz⟩
      exact ⟨sz,(zero_iff A (large.trans_eq sz.symm) a).mpr h⟩
  rw [point_probability,eq,Green51MatchingProfiles.matching_profile a nz]
  simp [miss_fraction,Cube]

theorem edge_transfer {n s : ℕ} (sz : 2≤ s) (big : 3≤Fintype.card (Cube n))
    (a : Cube n) (nz : a≠0) {δ : ℝ} (dp : 0<δ) (floor : 1≤δ*(2:ℝ)^n) :
    edge_failures n s (1-miss_fraction n s) (3*δ)⊆menu_failures n s 1 (δ*(2:ℝ)^n) := by
  intro A hA
  obtain ⟨mem,U,V,bad⟩ := mem_filter.mp hA
  by_contra out
  let p := miss_fraction n s
  have bound : |rect_atom A U V 0-area U V*p|≤2*δ := by
    apply atom_cut A U V 0 (by positivity)
    intro r
    have test : ∀ j,0≤atom_test 0 j ∧ atom_test 0 j≤1 := by
      intro j;unfold atom_test;split_ifs <;> norm_num
    have good : |score (phase r) (atom_test 0) A-score_mean s (phase r) (atom_test 0)|≤δ*(2:ℝ)^n :=
      (lt_of_not_ge (fun h => out (mem_filter.mpr ⟨mem,r,0,by simp,h⟩))).le
    have four := fourier_comparison s big _ test A r a nz p good
    rw [average_atom,exact_missing a nz sz,show miss_fraction n s=p by rfl,sub_self,abs_zero,mul_zero,add_zero] at four
    linarith only [four,floor]
  have zero := physical_zero A U V (sz.trans_eq (mem_powersetCard.mp mem).2.symm)
  rw [←event_sum,sum_singleton] at zero
  rw [zero,show area U V-(sumset_edges A U V:ℝ)/((2:ℝ)^n)^2-area U V*p=
    -((sumset_edges A U V:ℝ)/((2:ℝ)^n)^2-area U V*(1-p)) by ring,abs_neg] at bound
  change 3*δ≤|_-area U V*(1-p)| at bad
  linarith only [dp,bound,bad]

theorem finite_edge_tail {n s : ℕ} (dim : 2≤n) (sz : 2≤ s) (room : s≤2^n)
    {δ K : ℝ} (kp : 0<K) (dp : 0<δ) (cap : δ≤4*K) (floor : 1≤δ*(2:ℝ)^n)
    (budget : (s:ℝ)^2≤K*(2:ℝ)^n) :
    ((edge_failures n s (1-miss_fraction n s) (3*δ)).card:ℝ)/((2^n).choose s:ℝ)≤
      2*(2:ℝ)^n*exp (-(δ^2/(16*K))*((2:ℝ)^n/s)) := by
  have big : 3≤Fintype.card (Cube n) := by
    rw [show Fintype.card (Cube n)=2^n by simp [Cube]]
    exact (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) dim)
  have sub := edge_transfer sz big (direction_tag n) (tag_nonzero (by omega)) dp floor
  let η := δ/(4*K)
  have hp : 0<η := by dsimp [η];positivity
  have cut : η≤1 := (div_le_one (by positivity)).mpr cap
  have small : 4*η*K≤δ := by dsimp [η];field_simp;linarith
  have start := menu_bound room (by omega) (m:=1) dp hp cut small budget
  have eq : η*δ/4=δ^2/(16*K) := by dsimp [η];field_simp;ring
  rw [eq] at start
  apply (div_le_div_of_nonneg_right (show ((edge_failures n s (1-miss_fraction n s) (3*δ)).card:ℝ)≤
    (menu_failures n s 1 (δ*(2:ℝ)^n)).card by exact_mod_cast card_le_card sub) (by positivity)).trans
  simpa only [Nat.cast_one,mul_one,mul_left_comm,mul_assoc] using start

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.miss_fraction
#print axioms Green51PoissonCayleyMixing.exact_missing
#print axioms Green51PoissonCayleyMixing.edge_transfer
#print axioms Green51PoissonCayleyMixing.finite_edge_tail
