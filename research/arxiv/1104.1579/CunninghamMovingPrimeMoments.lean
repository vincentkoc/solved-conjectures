import CunninghamMovingResidueMoments
import CunninghamPrimeMomentTransfer

/-! The moment error at ordinary prime seeds is uniform in the chosen
prime moduli and in their unit roots below the moment cutoff. -/
namespace CunninghamChain.OrbitConcentration
open Finset Filter Topology Real OrbitMoments PrivateFactors PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

def momentConstant (K : ℕ) : ℝ := 2*exp 1*(2*K).factorial*2^K+1

theorem uniform_root_moment (bv : BombieriVinogradov) (K : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (S : Finset ℕ), S⊆(rootCut (4*(2*K+1)) x).primesLE →
      ∀ (a : (q : ℕ)→ZMod q), (∀ q∈S,IsUnit (a q)) →
        (∑ p∈x.primesLE,(score S (singletonTest a) p-mass S)^(2*K))/(x.primeCounting:ℝ) ≤
          momentConstant K*(loglogN x)^K := by
  let k := 2*K
  let h := 4*(k+1)
  have hp : 0<h := by dsimp [h];omega
  let C := log (2*exp 4)+1
  let A : ℝ := ((k:ℝ)+1)^k*3^k
  have lim := (relative_discrepancy bv k).const_mul A
  rw [mul_zero] at lim
  filter_upwards [(rootCut_top hp).eventually mass_upper,rootCut_size hp,
    loglog_top.eventually_ge_atTop (max C 1),lim.eventually_lt_const zero_lt_one,
    eventually_ge_atTop 2] with x yu size grow small hx
  intro S sub a ua
  let y := rootCut h x
  let P : ℝ := x.primeCounting
  let L := loglogN x
  have lp : 1≤L := (le_max_right C 1).trans grow
  have lg : 0<log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have ml : mass S≤2*L := by
    have u := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => 1/(q.totient:ℝ)) sub (by intros;positivity)).trans yu
    have ly := log_le_log (log_pos (by exact_mod_cast size.1 : (1:ℝ)<y))
      (log_le_log (by exact_mod_cast (show 0<y by have := size.1;omega) : (0:ℝ)<y) (by exact_mod_cast size.2.1 : (y:ℝ)≤x))
    rw [add_assoc] at u
    change mass S≤log (log y)+C at u
    change log (log y)≤L at ly
    linarith [(le_max_left C 1).trans grow]
  have nn : 0≤ mass S := sum_nonneg fun _ _ => by positivity
  have pp : 0<P := by dsimp [P];exact_mod_cast (Nat.pos_of_ne_zero fun e => by have := Nat.primeCounting_eq_zero_iff.mp e;omega)
  have pr (q : ℕ) (hq : q∈S) := (Nat.mem_primesLE.mp (sub hq)).2
  let (q : S) : NeZero (q:ℕ) := ⟨(pr q q.2).ne_zero⟩
  have major := residue_model_moment S a ua K (show 1≤2*L by linarith) ml
  let F := ∑ p∈x.primesLE,(score S (singletonTest a) p-mass S)^k
  let G := unitAverage S (fun ω => (unitScore S (singletonTest a) ω-mass S)^k)
  let E₁ := ∑ m∈Icc 1 (y^k),E x m
  let E₂ := ∑ m∈Icc 1 ⌊(x:ℝ)^(1/4:ℝ)⌋₊,E x m
  have raw := projection_error (fun _ : Unit => (1:ℝ)) (mass S) x k y 1 S (by have := size.1;omega) (by decide)
    pr (fun q hq => (Nat.mem_primesLE.mp (sub hq)).1) (fun _ => singletonTest a)
    (fun _ q hq z hz => (mem_singleton.mp hz) ▸ ua q hq) (fun _ _ _ => by simp [singletonTest])
  have up : F-P*G≤(((k:ℝ)+1)^k*E₁)*(1+mass S)^k := by
    apply (le_abs_self _).trans
    simpa [F,P,G,E₁,abs_of_nonneg nn] using raw
  have eb : E₁≤E₂ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (within_level k (by omega : 1≤x)))
    (fun m hm _ => E_nonneg x m (mem_Icc.mp hm).1)
  have en : 0≤E₂ := sum_nonneg fun m hm => E_nonneg x m (mem_Icc.mp hm).1
  have mup : (1+mass S)^k≤(3*log x)^k := by
    apply pow_le_pow_left₀ (by positivity) _ _
    change mass S≤2*log (log x) at ml
    linarith [log_le_sub_one_of_pos lg]
  have u := up.trans (mul_le_mul (mul_le_mul_of_nonneg_left eb (by positivity)) mup (by positivity) (by positivity))
  have gain : F/P-G≤A*((log x)^k*E₂/P) := by
    rw [show F/P-G=(F-P*G)/P by field_simp]
    apply (div_le_div_of_nonneg_right u pp.le).trans_eq
    dsimp [A]
    rw [mul_pow]
    ring
  change A*((log x)^k*E₂/P)<1 at small
  change G≤(2*exp 1*(2*K).factorial)*(2*L)^K at major
  rw [mul_pow] at major
  change F/P≤ momentConstant K*L^K
  dsimp only [momentConstant]
  nlinarith only [gain,small,major,one_le_pow₀ lp (n:=K)]

#print axioms uniform_root_moment
end
end CunninghamChain.OrbitConcentration
