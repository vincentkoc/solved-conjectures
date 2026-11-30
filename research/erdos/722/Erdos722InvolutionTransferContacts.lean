import Erdos722UniformForcedContacts

/-! Uniform-image disintegration and contact counts for a marked pair with
possibly unequal part sizes. This includes a single marked block when b = 0. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson PoissonOverlap
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def disjointOrbit (X : Type*) [Fintype X] [DecidableEq X] (a b : ℕ) : Finset (Finset X×Finset X) :=
  univ.filter fun z => z.1.card=a ∧ z.2.card=b ∧ Disjoint z.1 z.2

theorem mem_disjoint_orbit {a b : ℕ} {z : Finset X×Finset X} :
    z∈disjointOrbit X a b ↔ z.1.card=a ∧ z.2.card=b ∧ Disjoint z.1 z.2 := by simp [disjointOrbit]

theorem disjoint_orbit_preserved (g : Perm X) (a b : ℕ) (z : Finset X×Finset X) :
    z∈disjointOrbit X a b ↔ pairRelabel g z∈disjointOrbit X a b := by
  rw [mem_disjoint_orbit,mem_disjoint_orbit]
  change _ ↔ (z.1.map g.toEmbedding).card=a ∧ (z.2.map g.toEmbedding).card=b ∧
    Disjoint (z.1.map g.toEmbedding) (z.2.map g.toEmbedding)
  rw [card_map,card_map,disjoint_map]

theorem disjoint_orbit_sum {M : Type*} [AddCommMonoid M] {a b : ℕ} {s : Finset X × Finset X}
    (src : s∈disjointOrbit X a b) (f : Finset X × Finset X → Perm X → M) :
    ∑ g : Perm X,f (pairRelabel g s) g=
      ∑ u∈disjointOrbit X a b,∑ g∈pairFibre s.1 u.1 s.2 u.2,f u g := by
  classical
  have mem (g : Perm X) : pairRelabel g s∈disjointOrbit X a b := (disjoint_orbit_preserved g a b s).mp src
  calc
    _=∑ g : Perm X,∑ u∈disjointOrbit X a b,if pairRelabel g s=u then f u g else 0 := by
      apply sum_congr rfl
      intro g _
      simp [mem]
    _=∑ u∈disjointOrbit X a b,∑ g : Perm X,if pairRelabel g s=u then f u g else 0 := sum_comm
    _=_ := by
      apply sum_congr rfl
      intro u _
      rw [←sum_filter]
      congr 1
      ext g
      simp only [pairFibre,imageFibre,mem_filter,mem_univ,true_and,Prod.ext_iff]
      rfl

theorem disjoint_orbit_shape {a b : ℕ} {s t : Finset X × Finset X}
    (src : s∈disjointOrbit X a b) (dst : t∈disjointOrbit X a b) :
    s.1.card=t.1.card ∧ s.2.card=t.2.card ∧ (s.2∩s.1).card=(t.2∩t.1).card := by
  obtain ⟨p,q,d⟩ := mem_disjoint_orbit.mp src
  obtain ⟨c,f,e⟩ := mem_disjoint_orbit.mp dst
  exact ⟨p.trans c.symm,q.trans f.symm,by rw [disjoint_iff_inter_eq_empty.mp d.symm,
    disjoint_iff_inter_eq_empty.mp e.symm]⟩

theorem forced_disjoint_orbit_sum {a b : ℕ} {s t : Finset X × Finset X}
    (src : s∈disjointOrbit X a b) (dst : t∈disjointOrbit X a b)
    (f : Finset X × Finset X → Perm X → ℝ) :
    ∑ g : Perm X,f (pairRelabel g s) (forceMarked s.1 s.2 t.1 t.2 g)=
      ∑ u∈disjointOrbit X a b,∑ h∈pairFibre s.1 t.1 s.2 t.2,f u h := by
  rw [disjoint_orbit_sum src (fun u g => f u (forceMarked s.1 s.2 t.1 t.2 g))]
  apply sum_congr rfl
  intro u hu
  exact forced_marked_fibre_sum s.1 s.2 u.1 u.2 t.1 t.2 (disjoint_orbit_shape hu dst) (f u)

theorem forced_disjoint_orbit_count {a b : ℕ} {s t : Finset X × Finset X}
    (src : s∈disjointOrbit X a b) (dst : t∈disjointOrbit X a b)
    (f : Finset X × Finset X → Perm X → ℕ) :
    ∑ g : Perm X,f (pairRelabel g s) (forceMarked s.1 s.2 t.1 t.2 g)=
      ∑ u∈disjointOrbit X a b,∑ h∈pairFibre s.1 t.1 s.2 t.2,f u h := by
  exact_mod_cast forced_disjoint_orbit_sum src dst (fun u h => (f u h:ℝ))

theorem disjoint_orbit_fibre_size {a b : ℕ} {s t : Finset X × Finset X}
    (src : s∈disjointOrbit X a b) (dst : t∈disjointOrbit X a b) :
    (disjointOrbit X a b).card*(pairFibre s.1 t.1 s.2 t.2).card=(Fintype.card X).factorial := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_perm,Nat.cast_id] using
    (forced_disjoint_orbit_count src dst fun _ _ => 1).symm

theorem disjoint_orbit_contacts (U : Finset X) (a b : ℕ) :
    Fintype.card X*(markedContacts (disjointOrbit X a b) pairPoints U).card≤
      U.card*((disjointOrbit X a b).card*(a+b)) := by
  have hom (x y : X) : markedDegree (disjointOrbit X a b) pairPoints x=markedDegree (disjointOrbit X a b) pairPoints y :=
    degree_transport (pairRelabel (Equiv.swap x y)) (Equiv.swap x y) (Equiv.swap_apply_left x y)
      (disjoint_orbit_preserved (Equiv.swap x y) a b) (fun z _ => map_pair_points _ z)
  have size (z : Finset X×Finset X) (hz : z∈disjointOrbit X a b) : (pairPoints z).card=a+b := by
    obtain ⟨p,q,d⟩ := mem_disjoint_orbit.mp hz
    rw [pairPoints,card_union_of_disjoint d,p,q]
  simpa only [sum_congr rfl size,sum_const,nsmul_eq_mul,Nat.cast_id] using
    homogeneous_marked_contacts (disjointOrbit X a b) pairPoints U hom

theorem average_contacts {I : Type*} (T : Finset (Finset X×Finset X)) (m n : ℕ)
    (bound : ∀ U,Fintype.card X*(markedContacts T pairPoints U).card≤U.card*(T.card*n))
    (W : Finset I) (points : I → Finset X) (sizes : ∀ z∈W,(points z).card≤m) :
    Fintype.card X*(∑ t∈T,(markedContacts W points (pairPoints t)).card)≤(n*m)*(T.card*W.card) := by
  rw [marked_contacts_reciprocal,mul_sum]
  calc
    _ ≤ ∑ _z∈W,m*(T.card*n) := sum_le_sum fun z hz =>
      (bound _).trans (Nat.mul_le_mul_right _ (sizes z hz))
    _ = _ := by simp;ring

#print axioms disjointOrbit
#print axioms mem_disjoint_orbit
#print axioms disjoint_orbit_preserved
#print axioms disjoint_orbit_sum
#print axioms disjoint_orbit_shape
#print axioms forced_disjoint_orbit_sum
#print axioms forced_disjoint_orbit_count
#print axioms disjoint_orbit_fibre_size
#print axioms disjoint_orbit_contacts
#print axioms average_contacts
end
end Erdos722.PrescribedInvolution
