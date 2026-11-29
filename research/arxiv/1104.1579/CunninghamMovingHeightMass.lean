import CunninghamMomentCutoff

/-! Removing every prime up to the orbit determinant costs only a logarithm
of the number of sites in reciprocal-prime mass. -/
namespace CunninghamChain.OrbitConcentration
open Finset Filter Real Topology PrivateFactors OrbitMoments
noncomputable section

theorem cutoff_mass : ∃ C : ℝ,0≤C ∧ ∀ H : ℕ,
    mass (cutoff H).primesLE ≤ log (2*(H:ℝ)+1)+C := by
  obtain ⟨N,above⟩ := eventually_atTop.mp mass_upper
  let U := log (2*exp 4)+1
  let V := mass N.primesLE
  have vn : 0≤V := sum_nonneg fun _ _ => by positivity
  refine ⟨V+|log (log 2)|+|U|,by positivity,?_⟩
  intro H
  have one : (1:ℝ)≤2*(H:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) H]
  by_cases high : N≤cutoff H
  · have b := above (cutoff H) high
    have eq : (cutoff H:ℕ)=2^(2*H+1) := by simp [cutoff,pow_succ',pow_mul,Nat.mul_comm 2 H]
    rw [eq,Nat.cast_pow,Nat.cast_ofNat,log_pow,log_mul (by positivity) (log_pos (by norm_num : (1:ℝ)<2)).ne'] at b
    push_cast at b
    rw [←eq] at b
    linarith [le_abs_self (log (log 2)),le_abs_self U]
  · have inc : (cutoff H).primesLE⊆N.primesLE := fun _ h => Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp h).1.trans (by omega),(Nat.mem_primesLE.mp h).2⟩
    have le : mass (cutoff H).primesLE≤V := sum_le_sum_of_subset_of_nonneg inc (by intros;positivity)
    linarith [log_nonneg one,abs_nonneg (log (log 2)),abs_nonneg U]

theorem moving_root_mass {h : ℕ} (hp : 0<h) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ x : ℕ in atTop,∀ H : ℕ,
      loglogN x-C-log (2*(H:ℝ)+1) ≤ mass (moduli H (rootCut h x)) ∧
      mass (rootCut h x).primesLE ≤ loglogN x+C := by
  obtain ⟨C,cn,cut⟩ := cutoff_mass
  obtain ⟨D,dn,lower⟩ := root_mass 0 hp
  let U := log (2*exp 4)+1
  refine ⟨C+D+|U|,by positivity,?_⟩
  filter_upwards [lower,mass_upper,rootCut_size hp] with x close upper size
  intro H
  let y := rootCut h x
  have inc : y.primesLE⊆x.primesLE := fun _ hq => Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hq).1.trans size.2.1,(Nat.mem_primesLE.mp hq).2⟩
  have low : mass (moduli 0 y) ≤ mass y.primesLE :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
  have u : mass y.primesLE≤ mass x.primesLE := sum_le_sum_of_subset_of_nonneg inc (by intros;positivity)
  let A := y.primesLE.filter (fun q => ¬cutoff H<q)
  have part : mass (moduli H y)+mass A=mass y.primesLE := sum_filter_add_sum_filter_not ..
  have sub : A⊆(cutoff H).primesLE := fun _ hq => Nat.mem_primesLE.mpr
    ⟨le_of_not_gt (mem_filter.mp hq).2,(Nat.mem_primesLE.mp (mem_filter.mp hq).1).2⟩
  have cap : mass A≤ mass (cutoff H).primesLE := sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)
  have lo := (abs_le.mp close).1
  change -D≤ mass (moduli 0 y)-loglogN x at lo
  change mass x.primesLE≤loglogN x+log (2*exp 4)+1 at upper
  change _≤ mass (moduli H y) ∧ mass y.primesLE≤_
  constructor
  · linarith [cut H,abs_nonneg U]
  · dsimp only [U]
    linarith [le_abs_self U]

#print axioms moving_root_mass
end
end CunninghamChain.OrbitConcentration
