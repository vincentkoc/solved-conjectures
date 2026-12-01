import GilbreathAutomaticColumns

/-! Finite binary kernels prohibit arbitrarily long zero blocks when ones have positive density. -/
open Filter Finset
open scoped Topology
namespace Gilbreath.ColumnResidues

noncomputable def mass (x : Stream) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, if x i=0 then 0 else 1

private theorem dilated_mass (x : Stream) {δ : ℝ}
    (h : Tendsto (fun N : ℕ => mass x N/N) atTop (𝓝 δ)) (m : ℕ) :
    Tendsto (fun N : ℕ => mass x (m*N)/N) atTop (𝓝 ((m : ℝ)*δ)) := by
  rcases m with _|m
  · simp [mass]
  · have grow : Tendsto (fun N : ℕ => (m+1)*N) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_id
      intro n
      exact Nat.le_mul_of_pos_left _ (by omega)
    have base := (h.comp grow).const_mul ((m+1 : ℕ) : ℝ)
    apply base.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    change ((m+1 : ℕ) : ℝ)*(mass x ((m+1)*N)/(((m+1)*N : ℕ) : ℝ))=_
    push_cast
    field_simp

theorem dense_blocks (x : Stream) {δ : ℝ} (hd : 0 < δ)
    (h : Tendsto (fun N : ℕ => mass x N/N) atTop (𝓝 δ)) (m : ℕ) :
    ∀ᶠ N in atTop, ∃ r < N, x (N*m+r) ≠ 0 := by
  have pos := (dilated_mass x h (m+1)).sub (dilated_mass x h m)
  have eq : ((m+1 : ℕ) : ℝ)*δ-(m : ℝ)*δ=δ := by push_cast; ring
  rw [eq] at pos
  filter_upwards [pos.eventually (lt_mem_nhds hd)] with N hN
  by_contra! no
  have mass_eq : mass x ((m+1)*N)=mass x (m*N) := by
    unfold mass
    rw [Nat.add_mul,one_mul,sum_range_add]
    have empty : (∑ r ∈ range N, (if x (m*N+r)=0 then (0 : ℝ) else 1))=0 := by
      apply sum_eq_zero
      intro r hr
      rw [Nat.mul_comm m N,if_pos (no r (mem_range.mp hr))]
    rw [empty,add_zero]
  change 0 < mass x ((m+1)*N)/N - mass x (m*N)/N at hN
  rw [mass_eq,sub_self] at hN
  exact lt_irrefl _ hN

theorem kernel_bounded_runs (x : Stream) (auto : AutomaticSequence.IsAutomatic 2 x)
    {δ : ℝ} (hd : 0 < δ) (h : Tendsto (fun N : ℕ => mass x N/N) atTop (𝓝 δ)) :
    ∃ W : ℕ, ∀ start : ℕ, ∃ r < W, x (start+r) ≠ 0 := by
  obtain ⟨B,compress⟩ := bounded_prefixes x auto
  have allB : ∀ᶠ N in atTop, ∀ m ∈ range (B+1), ∃ r < N, x (N*m+r) ≠ 0 :=
    (eventually_all_finset _).mpr fun m _ => dense_blocks x hd h m
  have grows : Tendsto (fun t : ℕ => 2^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨t,good⟩ := (grows.eventually allB).exists
  let L := 2^t
  have lp : 0 < L := pow_pos (by decide) _
  refine ⟨2*L,fun start => ?_⟩
  let n := start/L+1
  obtain ⟨m,hm,eq⟩ := compress n
  obtain ⟨r,hr,nz⟩ := good m (mem_range.mpr (by omega))
  change r < L at hr
  have baseLo : start ≤ L*n := by
    dsimp [n]
    have a := Nat.mod_add_div start L
    have b := Nat.mod_lt start lp
    rw [Nat.mul_add_one]
    omega
  have baseHi : L*n ≤ start+L := by
    dsimp [n]; rw [Nat.mul_add_one]
    have := Nat.mod_add_div start L
    omega
  refine ⟨L*n+r-start,by omega,?_⟩
  rw [show start+(L*n+r-start)=L*n+r by omega,eq t r hr]
  exact nz

#print axioms Gilbreath.ColumnResidues.dense_blocks
#print axioms Gilbreath.ColumnResidues.kernel_bounded_runs
end Gilbreath.ColumnResidues
