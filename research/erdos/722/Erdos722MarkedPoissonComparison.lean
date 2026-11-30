import Erdos722PairedOrbitCoupling
import Erdos722SizeBiasedAtomError

/-! A total histogram discrepancy for forcing a marked pair of any fixed intersection shape. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv PoissonOverlap
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def markedCount (P T : Finset (Finset X × Finset X)) (g : Perm X) := (markedWinners P T g).card

def markedCouplingError (P T : Finset (Finset X × Finset X)) : ℝ :=
  ∑ s∈P,∑ t∈T,∑ g : Perm X,|(markedCount P T g:ℝ)+1-markedCount P T (forceMarked s.1 s.2 t.1 t.2 g)|

def pairOrbitCount (v a b i : ℕ) := v.choose a*(a.choose i*(v-a).choose (b-i))

theorem marked_atom_identity {P T : Finset (Finset X × Finset X)} {a b i : ℕ}
    (src : ∀ s∈P,s.1.card=a ∧ s.2.card=b ∧ (s.2∩s.1).card=i)
    (dst : ∀ t∈T,t.1.card=a ∧ t.2.card=b ∧ (t.2∩t.1).card=i) (j : ℕ) :
    (pairOrbitCount (Fintype.card X) a b i:ℝ)*((j:ℝ)+1)*histogram (markedCount P T) (j+1)-
      P.card*T.card*histogram (markedCount P T) j =
    ∑ s∈P,∑ t∈T,(histogram (fun g => markedCount P T (forceMarked s.1 s.2 t.1 t.2 g)) (j+1)-
      histogram (markedCount P T) j) := by
  let N := markedCount P T
  have weight : (∑ g : Perm X,(N g:ℝ)*(if N g=j+1 then 1 else 0))=
      ((j:ℝ)+1)*histogram N (j+1) := by
    rw [histogram,mul_sum]
    apply sum_congr rfl
    intro g _
    split <;> simp_all
  have law := marked_size_bias src dst (fun n => if n=j+1 then 1 else 0)
  change (∑ s∈P,∑ t∈T,histogram (fun g => N (forceMarked s.1 s.2 t.1 t.2 g)) (j+1))=
    (pairOrbitCount (Fintype.card X) a b i:ℝ)*(∑ g : Perm X,(N g:ℝ)*(if N g=j+1 then 1 else 0)) at law
  rw [weight] at law
  change _=∑ s∈P,∑ t∈T,(histogram (fun g => N (forceMarked s.1 s.2 t.1 t.2 g)) (j+1)-histogram N j)
  simp_rw [sum_sub_distrib]
  rw [law]
  simp only [sum_const,nsmul_eq_mul]
  dsimp [N]
  ring

theorem marked_atom_error {P T : Finset (Finset X × Finset X)} {a b i : ℕ}
    (src : ∀ s∈P,s.1.card=a ∧ s.2.card=b ∧ (s.2∩s.1).card=i)
    (dst : ∀ t∈T,t.1.card=a ∧ t.2.card=b ∧ (t.2∩t.1).card=i) (J : Finset ℕ) :
    ∑ j∈J, |(pairOrbitCount (Fintype.card X) a b i:ℝ)*((j:ℝ)+1)*histogram (markedCount P T) (j+1)-
      P.card*T.card*histogram (markedCount P T) j|≤2*markedCouplingError P T := by
  let cost (s t : Finset X × Finset X) (j : ℕ) :=
    histogram (fun g => markedCount P T (forceMarked s.1 s.2 t.1 t.2 g)) (j+1)-histogram (markedCount P T) j
  simp_rw [marked_atom_identity src dst]
  calc
    _≤∑ j∈J,∑ s∈P,∑ t∈T,|cost s t j| := by
      apply sum_le_sum
      intro j _
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _=∑ s∈P,∑ t∈T,∑ j∈J,|cost s t j| := by
      rw [sum_comm]
      simp_rw [sum_comm (s:=J) (t:=T)]
    _≤∑ s∈P,∑ t∈T,2*∑ g : Perm X,|(markedCount P T g:ℝ)+1-markedCount P T (forceMarked s.1 s.2 t.1 t.2 g)| :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => shifted_histogram_bound _ _ _
    _=_ := by simp only [markedCouplingError,mul_sum]

#print axioms markedCount
#print axioms markedCouplingError
#print axioms pairOrbitCount
#print axioms marked_atom_identity
#print axioms marked_atom_error
end
end Erdos722.OddRegularPoisson
