import Erdos722RelabellingProbability

/-! Total variation from a uniform forced-block coupling and an arbitrary comparison mean. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

theorem atom_residual_bound {v k : ℕ} {D T : Finset (Finset (Fin v))}
    (d : ∀ A∈D,A.card=k) (t : ∀ B∈T,B.card=k) (fits : k≤v) (S : Finset ℕ) :
    ∑ j∈S, |residual (overlapMean k D T) (relabellingAtom D T) j| ≤
      2*couplingError D T/((v.choose k:ℝ)*Fintype.card (Perm (Fin v))) := by
  let K : ℝ := v.choose k
  let G : ℝ := Fintype.card (Perm (Fin v))
  have kp : 0<K := by dsimp [K]; exact_mod_cast Nat.choose_pos fits
  have gp : 0<G := by dsimp [G]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Perm (Fin v)))
  have ident (j : ℕ) : |residual (overlapMean k D T) (relabellingAtom D T) j| =
      |K*((j:ℝ)+1)*histogram (common D T) (j+1)-D.card*T.card*histogram (common D T) j|/(K*G) := by
    rw [←abs_of_pos (mul_pos kp gp),←abs_div]
    congr 1
    change ((j:ℝ)+1)*(histogram _ (j+1)/G)-((D.card:ℝ)*T.card/K)*(histogram _ j/G)=_
    field_simp
  simp_rw [ident]
  rw [←sum_div]
  exact div_le_div_of_nonneg_right (finite_atom_error d t S) (mul_pos kp gp).le

theorem poisson_comparison {v k : ℕ} {D T : Finset (Finset (Fin v))}
    (d : ∀ A∈D,A.card=k) (t : ∀ B∈T,B.card=k) (fits : k≤v)
    {rate : ℝ} (nn : 0≤rate) (small : rate<1) :
    (∑' j, |relabellingAtom D T j-poissonAtom rate j|) ≤
      2*((2*couplingError D T/((v.choose k:ℝ)*Fintype.card (Perm (Fin v)))+
        |overlapMean k D T-rate|)/(1-rate)) := by
  let S := range (T.card+1)
  let q := relabellingAtom D T
  let μ := overlapMean k D T
  have supported (j : ℕ) (hj : j∉S) : |residual rate q j|=0 := by
    have above : T.card<j := by simpa [S,Nat.lt_succ_iff] using hj
    simp [residual,q,relabellingAtom_support D T above,relabellingAtom_support D T (j:=j+1) (by omega)]
  have hsum : HasSum (fun j => |residual rate q j|) (∑ j∈S,|residual rate q j|) :=
    hasSum_sum_of_ne_finset_zero supported
  have diff (j : ℕ) : |residual rate q j| ≤ |residual μ q j|+|μ-rate| * q j := by
    have h : residual rate q j=residual μ q j+(μ-rate)*q j := by dsimp [residual]; ring
    rw [h]
    simpa only [abs_mul,abs_of_nonneg (show 0≤q j from relabellingAtom_nonneg D T j)] using abs_add_le (residual μ q j) ((μ-rate)*q j)
  have total := sum_le_sum (s:=S) (fun j _ => diff j)
  rw [sum_add_distrib,←mul_sum,relabellingAtom_mass,mul_one] at total
  apply (poisson_l1_bound nn small (relabellingAtom_hasSum D T) (relabellingAtom_nonneg D T) hsum.summable).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0≤(2:ℝ))
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr small).le
  rw [hsum.tsum_eq]
  exact total.trans (add_le_add_left (atom_residual_bound d t fits S) _)

#print axioms atom_residual_bound
#print axioms poisson_comparison
end
end Erdos722.PoissonOverlap