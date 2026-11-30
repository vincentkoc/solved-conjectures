import Erdos722MarkedWinnerContacts
import Erdos722OddDistinguishedPair
import Erdos722UniformForcedContacts

/-! Sum the two unconditioned and the two forced contact costs at odd block size. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv PoissonOverlap
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def regularPairCost (P : Finset (Finset G × Finset G)) (k : ℕ) (s t : Finset G × Finset G)
    (g : Perm G) : ℕ :=
  let T := regularPairTargets G k
  let h := forceMarked s.1 s.2 t.1 t.2 g
  (markedCount (otherTouchingPairs P s) T g+(if s∈markedWinners P T g then 1 else 0)+
      (winnerContacts P T g (pairPoints t)).card)+
    ((winnerContacts P T h (pairPoints (pairRelabel g s))).card+markedCount (otherTouchingPairs P s) T h)

def oddCouplingBudget (k : ℕ) :=
  ((2+2*(2*k*(2*k)))*oddPairBudget k)+(k.factorial*2^(2*k))

theorem regular_pair_cost_sum {r k : ℕ} (rank : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (large : 8*k≤Fintype.card G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2) {s : Finset G × Finset G} (src : s∈P) (oriented : s.swap∉P) :
    Fintype.card G*(∑ t∈regularPairTargets G k,∑ g : Perm G,regularPairCost P k s t g)≤
      (regularPairTargets G k).card*(oddCouplingBudget k*(Fintype.card G).factorial) := by
  classical
  let v := Fintype.card G
  let T := regularPairTargets G k
  let C := oddPairBudget k
  let M := k.factorial*2^(2*k)
  let L := 2*k*(2*k)
  let Q := otherTouchingPairs P s
  let force (t : Finset G × Finset G) := forceMarked s.1 s.2 t.1 t.2
  have amb (z : Finset G × Finset G) (hz : z∈P) : z∈ambientPairs G k :=
    mem_ambientPairs.mpr ⟨uniform _ (source z hz).1,uniform _ (source z hz).2,apart z hz⟩
  have sa := amb s src
  have sup (h : Perm G) (z : Finset G × Finset G) (hz : z∈markedWinners P T h) :
      (pairPoints (pairRelabel h z)).card≤2*k := by
    obtain ⟨a,b,d⟩ := mem_ambientPairs.mp ((ambient_preserved h k z).mp (amb z (mem_filter.mp hz).1))
    simp only [pairPoints,card_union_of_disjoint d,a,b,two_mul,le_refl]
  have old : v*(∑ g : Perm G,markedCount Q T g)≤C*v.factorial := by
    simpa only [card_univ,Fintype.card_perm,v,Q,T,C,markedCount] using
      anchored_pair_bound rank size D uniform thin large P source apart src oriented univ (fun _ _ h _ => mem_univ h)
  have single : v*(∑ g : Perm G,if s∈markedWinners P T g then 1 else 0)≤M*v.factorial := by
    have base := distinguished_pair_rate (P:=P) (by omega : 2≤k) (by omega) sa
    have power : v≤v^(k-1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Fintype.card_pos : 0<v) (by omega : 1≤k-1)
    exact (Nat.mul_le_mul_right _ power).trans base
  have total : (∑ g : Perm G,markedCount P T g)≤C*v.factorial := by
    simpa only [card_univ,Fintype.card_perm] using all_marked_fibre_bound rank size D uniform thin
      large P source apart sa univ (fun _ _ h _ => mem_univ h)
  have cross : v*(∑ t∈T,∑ g : Perm G,(winnerContacts P T g (pairPoints t)).card)≤
      T.card*(L*C*v.factorial) := by
    rw [sum_comm,mul_sum]
    calc
      _≤∑ g : Perm G,L*(T.card*markedCount P T g) := sum_le_sum fun g _ =>
        regular_contact_sum k (2*k) _ _ (sup g)
      _=(L*T.card)*∑ g : Perm G,markedCount P T g := by simp only [mul_assoc,mul_sum]
      _≤(L*T.card)*(C*v.factorial) := Nat.mul_le_mul_left _ total
      _=_ := by ac_rfl
  have forced (t : Finset G × Finset G) (ht : t∈T) :
      v*(∑ g : Perm G,((winnerContacts P T (force t g) (pairPoints (pairRelabel g s))).card+
        markedCount Q T (force t g)))≤(L*C+C)*v.factorial := by
    have ta : t∈ambientPairs G k := (mem_filter.mp ht).1
    have one := forced_ambient_contact_sum sa ta (markedWinners P T)
      (fun h z => pairPoints (pairRelabel h z)) sup
    have cap := all_forced_winners_bound rank size D uniform thin large P source apart sa ta
    have one' : v*(∑ g : Perm G,(winnerContacts P T (force t g) (pairPoints (pairRelabel g s))).card)≤L*(C*v.factorial) :=
      one.trans (Nat.mul_le_mul_left _ cap)
    have two := force_count_bound sa ta (markedCount Q T)
      (anchored_marked_fibre_bound rank size D uniform thin large P source apart src oriented t)
    rw [sum_add_distrib,Nat.mul_add]
    exact (Nat.add_le_add one' two).trans_eq (by ring)
  have fixed : v*(∑ t∈T,∑ g : Perm G,((markedCount Q T g+(if s∈markedWinners P T g then 1 else 0))+
      ((winnerContacts P T (force t g) (pairPoints (pairRelabel g s))).card+markedCount Q T (force t g))))≤
      T.card*((C+M+(L*C+C))*v.factorial) := by
    rw [mul_sum]
    calc
      _≤∑ _t∈T,(C+M+(L*C+C))*v.factorial := by
        apply sum_le_sum
        intro t ht
        rw [sum_add_distrib,Nat.mul_add,sum_add_distrib,Nat.mul_add]
        exact (Nat.add_le_add (Nat.add_le_add old single) (forced t ht)).trans_eq (by ring)
      _=_ := by simp
  calc
    _=v*(∑ t∈T,∑ g : Perm G,((markedCount Q T g+(if s∈markedWinners P T g then 1 else 0))+
          ((winnerContacts P T (force t g) (pairPoints (pairRelabel g s))).card+markedCount Q T (force t g))))+
        v*(∑ t∈T,∑ g : Perm G,(winnerContacts P T g (pairPoints t)).card) := by
          simp only [regularPairCost,sum_add_distrib,Nat.mul_add,T,Q,force,v];ac_rfl
    _≤_ := Nat.add_le_add fixed cross
    _=_ := by dsimp only [oddCouplingBudget,L,C,M,v,T];ring

#print axioms regularPairCost
#print axioms oddCouplingBudget
#print axioms regular_pair_cost_sum
end
end Erdos722.OddRegularPoisson
