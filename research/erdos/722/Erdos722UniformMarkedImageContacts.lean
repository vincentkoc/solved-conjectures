import Erdos722InvolutionTransferContacts
import Erdos722InvolutionMarkedWins

/-! Contacts with an unconditioned target and with the old image after
forcing. Both estimates hold for every winner family of bounded support. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson RegularPacking PoissonOverlap
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] [DecidableEq X]

theorem forced_contact_average {a b m : ℕ} {s t : Finset X×Finset X}
    (src : s∈disjointOrbit X a b) (dst : t∈disjointOrbit X a b)
    (W : Perm X → Finset I) (points : Perm X → I → Finset X) (sizes : ∀ h,∀ z∈W h,(points h z).card≤m) :
    let f := forceMarked s.1 s.2 t.1 t.2
    Fintype.card X*(∑ g : Perm X,(markedContacts (W (f g)) (points (f g)) (pairPoints (pairRelabel g s))).card)≤
      ((a+b)*m)*∑ g : Perm X,(W (f g)).card := by
  let F := pairFibre s.1 t.1 s.2 t.2
  let K := disjointOrbit X a b
  have lhs := forced_disjoint_orbit_count src dst (fun u h => (markedContacts (W h) (points h) (pairPoints u)).card)
  have rhs := forced_disjoint_orbit_count src dst (fun _ h => (W h).card)
  dsimp only
  rw [lhs,rhs,sum_comm (s:=K) (t:=F),sum_comm (s:=K) (t:=F),mul_sum,mul_sum]
  apply sum_le_sum
  intro h _
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using average_contacts K m (a+b)
    (fun U => disjoint_orbit_contacts U a b) (W h) (points h) (sizes h)

theorem force_count_from_fibre {a b A B : ℕ} {s t : Finset X×Finset X}
    (src : s∈disjointOrbit X a b) (dst : t∈disjointOrbit X a b) (f : Perm X → ℕ)
    (h : A*(∑ g∈pairFibre s.1 t.1 s.2 t.2,f g)≤ B*(pairFibre s.1 t.1 s.2 t.2).card) :
    A*(∑ g : Perm X,f (forceMarked s.1 s.2 t.1 t.2 g))≤B*(Fintype.card X).factorial := by
  have eq := forced_disjoint_orbit_count src dst (fun _ h => f h)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  rw [eq,←disjoint_orbit_fibre_size src dst]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (disjointOrbit X a b).card h

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem left_fixed_iff (s q : G) (k : ℕ) (A : Finset G) :
    A.map (Equiv.mulLeft q).toEmbedding∈fixedBlocks s k ↔ A∈fixedBlocks s k := by
  simp only [fixedBlocks,mem_filter,mem_powersetCard,subset_univ,true_and,card_map]
  change _ ∧ rightImage (A.map (Equiv.mulLeft q).toEmbedding) s=_ ↔ _ ∧ rightImage A s=A
  rw [right_image_commutes_left,map_inj]

theorem single_target_contacts (s : G) (U : Finset G) (k : ℕ) :
    Fintype.card G*(markedContacts (markBlocks (fixedBlocks s k)) pairPoints U).card≤
      U.card*((markBlocks (fixedBlocks s k)).card*k) := by
  let T := markBlocks (fixedBlocks s k)
  have pres (q : G) (z : Finset G×Finset G) : z∈T ↔ pairRelabel (Equiv.mulLeft q) z∈T := by
    rw [mem_mark_blocks,mem_mark_blocks]
    change _ ↔ z.1.map (Equiv.mulLeft q).toEmbedding∈fixedBlocks s k ∧ z.2.map _=∅
    rw [left_fixed_iff,map_eq_empty]
  have hom (x y : G) : markedDegree T pairPoints x=markedDegree T pairPoints y := by
    let q := y*x⁻¹
    have xy : Equiv.mulLeft q x=y := by change (y*x⁻¹)*x=y; simp
    exact degree_transport (pairRelabel (Equiv.mulLeft q)) (Equiv.mulLeft q) xy (pres q) (fun z _ => map_pair_points _ z)
  have size (z : Finset G×Finset G) (hz : z∈T) : (pairPoints z).card=k := by
    obtain ⟨mem,eq⟩ := mem_mark_blocks.mp hz
    rw [pairPoints,eq,union_empty]
    exact (mem_prescribed_fixed.mp mem).1
  simpa only [sum_congr rfl size,sum_const,nsmul_eq_mul,Nat.cast_id] using homogeneous_marked_contacts T pairPoints U hom

#print axioms forced_contact_average
#print axioms force_count_from_fibre
#print axioms left_fixed_iff
#print axioms single_target_contacts
end
end Erdos722.PrescribedInvolution
