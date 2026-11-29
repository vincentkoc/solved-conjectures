import ThetaHardySignedTailMoving

/-! A single exceptional set controls every signed hyperbola cutoff in a fixed multiplicative window. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightMesh
open ThetaHardyLabelMoment ThetaHardySignedTailExceptions ThetaHardyPrimeShellScales
open ThetaHardyShellTransfer

theorem simultaneous (J K : ℕ) {η : ℝ} (he : 0<η) (j : 0<J) (budget : (1:ℝ)/J≤η) :
    ∀ᶠ M : ℕ in atTop,∀ X n : ℕ,n<X → M^2≤n → n∉bad X M K η →
      ∀ H : ℕ,J*M≤H → H≤K*M → |weighted H H n|<3*η*log n := by
  classical
  filter_upwards [ThetaHardySignedTailMesh.centered J K j,logs (J:=1) (by decide) he,eventually_gt_atTop 0]
    with M variation sizes m X n nx mx good H lo hi
  obtain ⟨lp,le,lt⟩ := sizes n (by simpa using mx)
  let q := H/M
  have qk : q≤K := (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel K m)
  have ref : |weighted (q*M) (q*M) n|<η*(1+log M) := lt_of_not_ge fun z =>
    good (mem_biUnion.mpr ⟨q,mem_Iic.mpr qk,mem_filter.mpr ⟨mem_range.mpr nx,z⟩⟩)
  have v := variation n H lo hi
  have invBound : (1+log M)/J≤η*(1+log M) := by
    rw [div_eq_inv_mul];simpa only [one_div] using mul_le_mul_of_nonneg_right budget lp.le
  have tri := abs_add_le (weighted H H n-weighted (q*M) (q*M) n) (weighted (q*M) (q*M) n)
  rw [sub_add_cancel] at tri
  change |weighted H H n-weighted (q*M) (q*M) n|≤(1+log M)/J+1 at v
  linarith only [tri,v,ref,invBound,mul_le_mul_of_nonneg_left le he.le,lt]

theorem shell {P : ℕ → Prop} {M : ℕ → ℕ} (grow : Tendsto M atTop atTop)
    (K : ℕ) {η D : ℝ} (he : 0<η) (d : 0≤D)
    (bounds : ∀ᶠ k : ℕ in atTop,(M k)^2≤4^(k+1) ∧
      (1+log ((2^k:ℕ):ℝ))^2≤D*(1+log (M k:ℝ))^2 ∧
      window P (4^k) (4^(k+1))⊆bad (4^(k+1)) (M k) K η) :
    ThetaHardyPrimeExceptionFilter.thin P := by
  classical
  obtain ⟨C,c,est⟩ := ThetaHardySignedTailExceptions.bound K he
  apply prime_bound P (a:=1) (by decide) (B:=4*D*C) (by positivity)
  filter_upwards [grow.eventually_gt_atTop 0,bounds] with k m h
  rw [one_mul,one_mul]
  obtain ⟨mx,l,inc⟩ := h
  have card : ((window P (4^k) (4^(k+1))).card:ℝ)≤(bad (4^(k+1)) (M k) K η).card := by exact_mod_cast card_le_card inc
  have q := mul_le_mul card l (sq_nonneg _) (Nat.cast_nonneg _)
  apply q.trans
  rw [←mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (est _ _ m mx) d).trans_eq
  push_cast
  rw [pow_succ]
  ring

end Arxiv.«2501.03234».ThetaHardyPowerHeightMesh
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightMesh.simultaneous
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightMesh.shell
