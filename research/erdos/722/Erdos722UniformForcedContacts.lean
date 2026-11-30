import Erdos722MarkedFibreIndependence

/-! Averaging contacts over a uniform old marked image or over the regular target pair. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv PoissonOverlap
open scoped Classical
noncomputable section
variable {X I J : Type*} [DecidableEq X]

theorem marked_contacts_reciprocal (P : Finset I) (Q : Finset J) (A : I → Finset X) (B : J → Finset X) :
    ∑ i∈P,(markedContacts Q B (A i)).card=∑ j∈Q,(markedContacts P A (B j)).card := by
  classical
  simp only [markedContacts,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [disjoint_comm (a:=B j) (b:=A i)]

variable [Fintype X]

theorem ambient_contact_sum (k m : ℕ) (W : Finset I) (points : I → Finset X)
    (sizes : ∀ z∈W,(points z).card≤m) :
    Fintype.card X*(∑ t∈ambientPairs X k,(markedContacts W points (pairPoints t)).card)≤
      (2*k*m)*((ambientPairs X k).card*W.card) := by
  classical
  rw [marked_contacts_reciprocal,mul_sum]
  calc
    _≤∑ _z∈W,m*((ambientPairs X k).card*(2*k)) := sum_le_sum fun z hz =>
      (ambient_pair_contacts (points z) k).trans (Nat.mul_le_mul_right _ (sizes z hz))
    _=_ := by simp;ring

theorem forced_ambient_contact_sum {k m : ℕ} {s t : Finset X × Finset X}
    (src : s∈ambientPairs X k) (dst : t∈ambientPairs X k) (W : Perm X → Finset I)
    (points : Perm X → I → Finset X) (sizes : ∀ h,∀ z∈W h,(points h z).card≤m) :
    let f := forceMarked s.1 s.2 t.1 t.2
    Fintype.card X*(∑ g : Perm X,(markedContacts (W (f g)) (points (f g)) (pairPoints (pairRelabel g s))).card)≤
      (2*k*m)*∑ g : Perm X,(W (f g)).card := by
  classical
  let F := pairFibre s.1 t.1 s.2 t.2
  let K := ambientPairs X k
  have lhs := old_image_forced_count src dst (fun u h => (markedContacts (W h) (points h) (pairPoints u)).card)
  have rhs := old_image_forced_count src dst (fun _ h => (W h).card)
  dsimp only
  rw [lhs,rhs,sum_comm (s:=K) (t:=F),sum_comm (s:=K) (t:=F),mul_sum,mul_sum]
  apply sum_le_sum
  intro h _
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using ambient_contact_sum k m (W h) (points h) (sizes h)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem regular_contact_sum (k m : ℕ) (W : Finset I) (points : I → Finset G)
    (sizes : ∀ z∈W,(points z).card≤m) :
    Fintype.card G*(∑ t∈regularPairTargets G k,(markedContacts W points (pairPoints t)).card)≤
      (2*k*m)*((regularPairTargets G k).card*W.card) := by
  classical
  rw [marked_contacts_reciprocal,mul_sum]
  calc
    _≤∑ _z∈W,m*((regularPairTargets G k).card*(2*k)) := sum_le_sum fun z hz =>
      (regular_pair_contacts (points z) k).trans (Nat.mul_le_mul_right _ (sizes z hz))
    _=_ := by simp;ring

#print axioms marked_contacts_reciprocal
#print axioms ambient_contact_sum
#print axioms forced_ambient_contact_sum
#print axioms regular_contact_sum
end
end Erdos722.OddRegularPoisson
