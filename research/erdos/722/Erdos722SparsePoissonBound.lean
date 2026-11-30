import Erdos722SparseCouplingError
import Erdos722SteinerPoissonComparison

/-! A uniform Poisson error estimate at bounded mean from the block count and maximum point degree. -/
namespace Erdos722.SparseTarget
open Finset Equiv GlobalOverlap PoissonOverlap HigherRegularPacking
noncomputable section

theorem sparse_old_scale {v r k d t C : ℕ} (rank : 1≤r) (rk : r<k) (large : 4*k≤v)
    (ds : d≤v^r) (ts : t≤C*v^(k-r)) :
    v*k*(t*v^(r-1)+d*(C*v^(k-r-1))) ≤
      (2*k*C*(2^k*k.factorial))*v.choose k := by
  have a : v*v^(k-r)*v^(r-1)=v^k := by rw [←pow_succ',←pow_add];congr 1;omega
  have b : v*v^r*v^(k-r-1)=v^k := by rw [←pow_succ',←pow_add];congr 1;omega
  have cut := sphere_denominator (i:=0) large
  simp only [Nat.sub_zero] at cut
  have cap := cut.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose k (Nat.sub_le v k)))
  calc
    _ ≤ v*k*((C*v^(k-r))*v^(r-1)+v^r*(C*v^(k-r-1))) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ ts) (Nat.mul_le_mul_right _ ds))
    _ = k*C*(v*v^(k-r)*v^(r-1))+k*C*(v*v^r*v^(k-r-1)) := by ring
    _ = (2*k*C)*v^k := by rw [a,b];ring
    _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left (2*k*C) cap

def sparseConstant (r k C : ℕ) :=
  2*k*C*(2^k*k.factorial)+(k^2*(C*tailScale k 0 r)+(k*C)*tailScale k 1 r)

theorem scaled_sparse_error {v r k C : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (target : ∀ B∈T,B.card=k) (rank : 1≤r) (rk : r<k) (large : 4*k≤v)
    (size : T.card≤C*v^(k-r)) (degrees : ∀ x,pointLoad T x≤C*v^(k-r-1))
    (small : overlapMean k D T≤1) :
    (v:ℝ)*(couplingError D T/((v.choose k:ℝ)*Fintype.card (Perm (Fin v)))) ≤ sparseConstant r k C := by
  let K : ℝ := v.choose k
  let G : ℝ := Fintype.card (Perm (Fin v))
  let μ := overlapMean k D T
  let E := 2*k*C*(2^k*k.factorial)
  let N := k^2*(C*tailScale k 0 r)+(k*C)*tailScale k 1 r
  have kp : 0<K := by dsimp [K];exact_mod_cast Nat.choose_pos (by omega : k≤v)
  have gp : 0<G := by dsimp [G];exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Perm (Fin v)))
  have sz : (D.card:ℝ)*T.card=μ*K := (div_mul_cancel₀ _ kp.ne').symm
  have cnt : (∑ g : Perm (Fin v),(common D T g:ℝ))=μ*G := mean_identity uniform target (by omega)
  have dc : D.card≤v^r := by
    have n := partial_block_count D uniform thin
    rw [Fintype.card_fin] at n
    exact (Nat.le_mul_of_pos_right _ (Nat.choose_pos rk.le)).trans (n.trans (Nat.choose_le_pow ..))
  have dl (x : Fin v) : pointLoad D x≤v^(r-1) := by
    simpa only [Fintype.card_fin] using partial_point_load uniform thin rank rk.le x
  have init := sparse_old_scale rank rk large dc size
  have old : (v:ℝ)*k*(T.card*(v:ℝ)^(r-1)+D.card*(C*(v:ℝ)^(k-r-1)))≤E*K := by dsimp only [E,K];exact_mod_cast init
  have raw := sparse_coupling_raw uniform target (by omega) dl degrees
    (fun _ a _ b => sparse_tail_all uniform thin target a b rk.le large size)
    (fun _ a _ b => sparse_tail_touch uniform thin target a b rk large degrees)
  change (v:ℝ)*couplingError D T ≤ ((v*k*(T.card*v^(r-1)+D.card*(C*v^(k-r-1)))*(∑ g : Perm (Fin v),common D T g)
    +N*D.card*T.card*Fintype.card (Perm (Fin v)) : ℕ):ℝ) at raw
  push_cast at raw
  change (v:ℝ)*(couplingError D T/(K*G))≤_
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos kp gp)]
  calc
    _ ≤ (v:ℝ)*k*(T.card*(v:ℝ)^(r-1)+D.card*(C*(v:ℝ)^(k-r-1)))*(∑ g : Perm (Fin v),(common D T g:ℝ))
        + (N:ℝ)*((D.card:ℝ)*T.card)*G := by convert raw using 1;dsimp [G];ring
    _ ≤ (E*K)*(μ*G)+(N:ℝ)*(μ*K)*G := by
      rw [←sz,←cnt]
      exact add_le_add (mul_le_mul_of_nonneg_right old (sum_nonneg fun _ _ => Nat.cast_nonneg _)) le_rfl
    _ = ((E:ℝ)+N)*(K*G)*μ := by ring
    _ ≤ ((E:ℝ)+N)*(K*G)*1 := mul_le_mul_of_nonneg_left small (mul_nonneg (by positivity) (mul_pos kp gp).le)
    _ = _ := by simp [sparseConstant,E,N]

theorem sparse_poisson_comparison {v r k C : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (target : ∀ B∈T,B.card=k) (rank : 1≤r) (rk : r<k) (large : 4*k≤v)
    (size : T.card≤C*v^(k-r)) (degrees : ∀ x,pointLoad T x≤C*v^(k-r-1))
    (small : overlapMean k D T≤1) {rate q : ℝ} (nn : 0≤rate) (le : rate≤q) (limit : q<1) :
    (∑' j, |relabellingAtom D T j-poissonAtom rate j|) ≤
      2*((2*((sparseConstant r k C:ℝ)/v)+|overlapMean k D T-rate|)/(1-q)) := by
  let z := couplingError D T/((v.choose k:ℝ)*Fintype.card (Perm (Fin v)))
  let M : ℝ := sparseConstant r k C
  have main := poisson_comparison uniform target (by omega) nn (le.trans_lt limit)
  rw [mul_div_assoc] at main
  have hv : (0:ℝ)<v := by exact_mod_cast (by omega : 0<v)
  have bound : z≤M/v := (le_div_iff₀ hv).mpr (by
    rw [mul_comm]
    exact scaled_sparse_error uniform thin target rank rk large size degrees small)
  apply main.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div₀ _ (add_le_add (mul_le_mul_of_nonneg_left bound (by norm_num)) le_rfl)
    (sub_pos.mpr limit) (sub_le_sub_left le 1)
  exact add_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) hv.le)) (abs_nonneg _)

theorem sparse_poisson_bound {v r k C : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (target : ∀ B∈T,B.card=k) (rank : 1≤r) (rk : r<k) (large : 4*k≤v)
    (size : T.card≤C*v^(k-r)) (degrees : ∀ x,pointLoad T x≤C*v^(k-r-1))
    {q : ℝ} (small : overlapMean k D T≤q) (limit : q<1) :
    (∑' j, |relabellingAtom D T j-poissonAtom (overlapMean k D T) j|) ≤
      4*(sparseConstant r k C:ℝ)/(v*(1-q)) := by
  have nn : 0≤overlapMean k D T := by dsimp [overlapMean];positivity
  have h := sparse_poisson_comparison uniform thin target rank rk large size degrees
    (small.trans limit.le) nn small limit
  rw [sub_self,abs_zero,add_zero] at h
  apply h.trans_eq
  have hv : (0:ℝ)<v := by exact_mod_cast (by omega : 0<v)
  field_simp
  ring

#print axioms sparse_poisson_comparison
#print axioms sparse_poisson_bound

#print axioms sparse_old_scale
#print axioms scaled_sparse_error
end
end Erdos722.SparseTarget
