import Erdos722InvolutionLocalBudgets
import Erdos722UniformMarkedImageContacts
import Erdos722MixedPoissonRecurrence

/-! The switch may force either an invariant block or an exchanged pair. Bound
the old source, old target, forced source, and forced old-image contacts in one estimate. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson RegularPacking PoissonOverlap
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def switchBudget (k : ℕ) := unforcedBudget k+k.factorial*2^(2*k)+
  ((2*k*(2*k))*fullBudget k+fullBudget k)+(2*k*(2*k))*fullBudget k

def switchCharge (P T : Finset (Finset G×Finset G)) (a t : Finset G×Finset G) (g : Perm G) : ℕ :=
  let h := forceMarked a.1 a.2 t.1 t.2 g
  (markedCount (otherTouchingPairs P a) T g+(if a∈markedWinners P T g then 1 else 0)+
      (winnerContacts P T g (pairPoints t)).card)+
    ((winnerContacts P T h (pairPoints (pairRelabel g a))).card+markedCount (otherTouchingPairs P a) T h)

theorem switch_charge_sum {r b : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    {s : G} (ord : orderOf s=2) (large : 8*(2*r)≤Fintype.card G) (bk : b≤2*r)
    {a : Finset G×Finset G} (src : a∈mixedSources D) (sa : a∈disjointOrbit G (2*r) b)
    (R : Finset (Finset G×Finset G)) (dst : R⊆mixedTargets s (2*r)) (sh : R⊆disjointOrbit G (2*r) b)
    (hom : ∀ U,Fintype.card G*(markedContacts R pairPoints U).card≤U.card*(R.card*(2*r+b))) :
    Fintype.card G*(∑ t∈R,∑ g : Perm G,switchCharge (mixedSources D) (mixedTargets s (2*r)) a t g)≤
      R.card*(switchBudget (2*r)*(Fintype.card G).factorial) := by
  let k := 2*r
  let v := Fintype.card G
  let P := mixedSources D
  let T := mixedTargets s k
  let C := fullBudget k
  let M := k.factorial*2^(2*k)
  let B := unforcedBudget k
  let L := 2*k*(2*k)
  let Q := otherTouchingPairs P a
  let force (t : Finset G×Finset G) := forceMarked a.1 a.2 t.1 t.2
  have sz : (k+b)*(2*k)≤L := Nat.mul_le_mul_right _ (by dsimp [k];omega)
  have sup (h : Perm G) (z : Finset G×Finset G) (hz : z∈markedWinners P T h) :
      (pairPoints (pairRelabel h z)).card≤2*k := by
    rw [←map_pair_points,card_map]
    exact mixed_support_card uniform (mem_filter.mp hz).1
  have old : v*(∑ g : Perm G,markedCount Q T g)≤B*v.factorial :=
    other_before_force rank D uniform thin ord large src
  have single : v*(∑ g : Perm G,if a∈markedWinners P T g then 1 else 0)≤M*v.factorial := by
    have iff (g : Perm G) : a∈markedWinners P T g ↔ pairRelabel g a∈T :=
      ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨src,h⟩⟩
    simp_rw [iff]
    simpa only [card_filter] using individual_frequency rank D uniform ord (by omega) src
  have uc : (pairPoints a).card≤2*k := mixed_support_card uniform src
  have room : 2*((pairPoints a).card+2*(2*r))≤v := by dsimp [k] at uc;dsimp [v];omega
  have total : (∑ g : Perm G,markedCount P T g)≤C*v.factorial := by
    have h := stable_total rank D uniform thin (pairPoints a) room ord univ (fun _ _ g _ => mem_univ g)
    simp only [card_univ,Fintype.card_perm] at h
    exact h.trans (Nat.mul_le_mul_right _ (local_budget_mono uc k))
  have cross : v*(∑ t∈R,∑ g : Perm G,(winnerContacts P T g (pairPoints t)).card)≤R.card*(L*C*v.factorial) := by
    rw [sum_comm,mul_sum]
    calc
      _≤∑ g : Perm G,L*(R.card*markedCount P T g) := sum_le_sum fun g _ =>
        (average_contacts R (2*k) (k+b) hom _ _ (sup g)).trans (Nat.mul_le_mul_right _ sz)
      _=(L*R.card)*∑ g : Perm G,markedCount P T g := by simp only [mul_assoc,mul_sum]
      _≤(L*R.card)*(C*v.factorial) := Nat.mul_le_mul_left _ total
      _=_ := by ac_rfl
  have forced (t : Finset G×Finset G) (ht : t∈R) :
      v*(∑ g : Perm G,((winnerContacts P T (force t g) (pairPoints (pairRelabel g a))).card+
        markedCount Q T (force t g)))≤(L*C+C)*v.factorial := by
    let F := pairFibre a.1 t.1 a.2 t.2
    have ta := sh ht
    have one := forced_contact_average sa ta (markedWinners P T) (fun h z => pairPoints (pairRelabel h z)) sup
    have raw := stable_total rank D uniform thin (pairPoints a) room ord F (marked_fibre_stable a.1 a.2 t.1 t.2)
    have cap := force_count_from_fibre (A:=1) sa ta (markedCount P T) (by
      rw [one_mul];exact raw.trans (Nat.mul_le_mul_right _ (local_budget_mono uc k)))
    rw [one_mul] at cap
    have one' : v*(∑ g : Perm G,(winnerContacts P T (force t g) (pairPoints (pairRelabel g a))).card)≤L*(C*v.factorial) :=
      one.trans (Nat.mul_le_mul sz cap)
    have two := force_count_from_fibre sa ta (markedCount Q T)
      (other_after_force rank D uniform thin ord large src (dst ht))
    rw [sum_add_distrib,Nat.mul_add]
    exact (Nat.add_le_add one' two).trans_eq (by ring)
  have fixed : v*(∑ t∈R,∑ g : Perm G,((markedCount Q T g+(if a∈markedWinners P T g then 1 else 0))+
      ((winnerContacts P T (force t g) (pairPoints (pairRelabel g a))).card+markedCount Q T (force t g))))≤
      R.card*((B+M+(L*C+C))*v.factorial) := by
    rw [mul_sum]
    calc
      _≤∑ _t∈R,(B+M+(L*C+C))*v.factorial := by
        apply sum_le_sum
        intro t ht
        rw [sum_add_distrib,Nat.mul_add,sum_add_distrib,Nat.mul_add]
        exact (Nat.add_le_add (Nat.add_le_add old single) (forced t ht)).trans_eq (by ring)
      _=_ := by simp
  calc
    _=v*(∑ t∈R,∑ g : Perm G,((markedCount Q T g+(if a∈markedWinners P T g then 1 else 0))+
          ((winnerContacts P T (force t g) (pairPoints (pairRelabel g a))).card+markedCount Q T (force t g))))+
        v*(∑ t∈R,∑ g : Perm G,(winnerContacts P T g (pairPoints t)).card) := by
          simp only [switchCharge,sum_add_distrib,Nat.mul_add,P,T,Q,force,v,k];ac_rfl
    _≤_ := Nat.add_le_add fixed cross
    _=_ := by dsimp only [switchBudget,B,M,L,C,k,v];ring

#print axioms switchBudget
#print axioms switchCharge
#print axioms switch_charge_sum
end
end Erdos722.PrescribedInvolution
