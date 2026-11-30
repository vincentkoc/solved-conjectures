import Erdos722MarkedPoissonComparison

/-! A uniform relabelling gives a probability distribution on marked winner counts.
The size-bias recurrence compares all its atoms with a Poisson law. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv PoissonOverlap
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def markedAtom (P T : Finset (Finset X × Finset X)) (j : ℕ) : ℝ :=
  histogram (markedCount P T) j/Fintype.card (Perm X)

def markedMean (P T : Finset (Finset X × Finset X)) (a b i : ℕ) : ℝ :=
  (P.card:ℝ)*T.card/pairOrbitCount (Fintype.card X) a b i

theorem marked_atom_mass (P T : Finset (Finset X × Finset X)) :
    (∑ j∈range (P.card+1),markedAtom P T j)=1 := by
  simp only [markedAtom,←sum_div,histogram]
  rw [sum_comm]
  have mem (g : Perm X) : markedCount P T g∈range (P.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_filter_le ..))
  simp [sum_ite_eq,mem,Fintype.card_ne_zero]

theorem marked_atom_support (P T : Finset (Finset X × Finset X)) {j : ℕ} (above : P.card<j) :
    markedAtom P T j=0 := by
  have never (g : Perm X) : markedCount P T g≠j := by
    have h : markedCount P T g≤P.card := card_filter_le ..
    omega
  simp [markedAtom,histogram,never]

theorem marked_residual_bound {P T : Finset (Finset X × Finset X)} {a b i : ℕ}
    (src : ∀ s∈P,s.1.card=a ∧ s.2.card=b ∧ (s.2∩s.1).card=i)
    (dst : ∀ t∈T,t.1.card=a ∧ t.2.card=b ∧ (t.2∩t.1).card=i)
    (fits : 0<pairOrbitCount (Fintype.card X) a b i) (J : Finset ℕ) :
    (∑ j∈J,|PoissonOverlap.residual (markedMean P T a b i) (markedAtom P T) j|)≤
      2*markedCouplingError P T/((pairOrbitCount (Fintype.card X) a b i:ℝ)*Fintype.card (Perm X)) := by
  let K : ℝ := pairOrbitCount (Fintype.card X) a b i
  let N : ℝ := Fintype.card (Perm X)
  have kp : 0<K := Nat.cast_pos.mpr fits
  have np : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have eq (j : ℕ) : |PoissonOverlap.residual (markedMean P T a b i) (markedAtom P T) j|=
      |K*((j:ℝ)+1)*histogram (markedCount P T) (j+1)-P.card*T.card*histogram (markedCount P T) j|/(K*N) := by
    rw [←abs_of_pos (mul_pos kp np),←abs_div]
    congr 1
    change ((j:ℝ)+1)*(histogram _ (j+1)/N)-((P.card:ℝ)*T.card/K)*(histogram _ j/N)=_
    field_simp
  simp_rw [eq]
  rw [←sum_div]
  exact div_le_div_of_nonneg_right (marked_atom_error src dst J) (mul_pos kp np).le

theorem marked_poisson_comparison {P T : Finset (Finset X × Finset X)} {a b i : ℕ}
    (src : ∀ s∈P,s.1.card=a ∧ s.2.card=b ∧ (s.2∩s.1).card=i)
    (dst : ∀ t∈T,t.1.card=a ∧ t.2.card=b ∧ (t.2∩t.1).card=i)
    (fits : 0<pairOrbitCount (Fintype.card X) a b i) {rate : ℝ} (nn : 0≤rate) (small : rate<1) :
    (∑' j,|markedAtom P T j-poissonAtom rate j|)≤
      2*((2*markedCouplingError P T/((pairOrbitCount (Fintype.card X) a b i:ℝ)*Fintype.card (Perm X))+
        |markedMean P T a b i-rate|)/(1-rate)) := by
  let J := range (P.card+1)
  let q := markedAtom P T
  let μ := markedMean P T a b i
  have zero (j : ℕ) (hj : j∉J) : q j=0 :=
    marked_atom_support P T (by simpa [J,Nat.lt_succ_iff] using hj)
  have mass : HasSum q 1 := by
    rw [←marked_atom_mass P T]
    exact hasSum_sum_of_ne_finset_zero zero
  have pos (j : ℕ) : 0≤q j := by dsimp [q,markedAtom,histogram];positivity
  have off (j : ℕ) (hj : j∉J) : |PoissonOverlap.residual rate q j|=0 := by
    have above : P.card<j := by simpa [J,Nat.lt_succ_iff] using hj
    simp [PoissonOverlap.residual,q,marked_atom_support P T above,marked_atom_support P T (j:=j+1) (by omega)]
  have support : HasSum (fun j => |PoissonOverlap.residual rate q j|) (∑ j∈J,|PoissonOverlap.residual rate q j|) :=
    hasSum_sum_of_ne_finset_zero off
  have step (j : ℕ) : |PoissonOverlap.residual rate q j|≤|PoissonOverlap.residual μ q j|+|μ-rate| * q j := by
    have h : PoissonOverlap.residual rate q j=PoissonOverlap.residual μ q j+(μ-rate)*q j := by dsimp [PoissonOverlap.residual];ring
    rw [h]
    simpa only [abs_mul,abs_of_nonneg (pos j)] using abs_add_le (PoissonOverlap.residual μ q j) ((μ-rate)*q j)
  have total := sum_le_sum (s:=J) (fun j _ => step j)
  rw [sum_add_distrib,←mul_sum,marked_atom_mass,mul_one] at total
  apply (poisson_l1_bound nn small mass pos support.summable).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0≤(2:ℝ))
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr small).le
  rw [support.tsum_eq]
  exact total.trans (add_le_add_left (marked_residual_bound src dst fits J) _)

#print axioms markedAtom
#print axioms markedMean
#print axioms marked_atom_mass
#print axioms marked_atom_support
#print axioms marked_residual_bound
#print axioms marked_poisson_comparison
end
end Erdos722.OddRegularPoisson
