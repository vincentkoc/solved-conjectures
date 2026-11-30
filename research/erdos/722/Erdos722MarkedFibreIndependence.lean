import Erdos722RegularPairTargets

/-! The old marked image and the forced labelling are independent, even for observables that
depend on both. This keeps the original partition when two pairs share their point union. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv PoissonOverlap
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem marked_image_disintegration {M : Type*} [AddCommMonoid M] {k : ℕ} {s : Finset X × Finset X}
    (src : s∈ambientPairs X k) (f : Finset X × Finset X → Perm X → M) :
    ∑ g : Perm X,f (pairRelabel g s) g=
      ∑ u∈ambientPairs X k,∑ g∈pairFibre s.1 u.1 s.2 u.2,f u g := by
  classical
  have mem (g : Perm X) : pairRelabel g s∈ambientPairs X k := (ambient_preserved g k s).mp src
  calc
    _=∑ g : Perm X,∑ u∈ambientPairs X k,if pairRelabel g s=u then f u g else 0 := by
      apply sum_congr rfl
      intro g _
      simp [mem]
    _=∑ u∈ambientPairs X k,∑ g : Perm X,if pairRelabel g s=u then f u g else 0 := sum_comm
    _=_ := by
      apply sum_congr rfl
      intro u _
      rw [←sum_filter]
      congr 1
      ext g
      simp only [pairFibre,imageFibre,mem_filter,mem_univ,true_and,Prod.ext_iff]
      rfl

theorem ordered_pair_shape {k : ℕ} {s t : Finset X × Finset X}
    (src : s∈ambientPairs X k) (dst : t∈ambientPairs X k) :
    s.1.card=t.1.card ∧ s.2.card=t.2.card ∧ (s.2∩s.1).card=(t.2∩t.1).card := by
  obtain ⟨a,b,d⟩ := mem_ambientPairs.mp src
  obtain ⟨c,f,e⟩ := mem_ambientPairs.mp dst
  exact ⟨a.trans c.symm,b.trans f.symm,by rw [disjoint_iff_inter_eq_empty.mp d.symm,
    disjoint_iff_inter_eq_empty.mp e.symm]⟩

theorem old_image_forced_sum {k : ℕ} {s t : Finset X × Finset X}
    (src : s∈ambientPairs X k) (dst : t∈ambientPairs X k)
    (f : Finset X × Finset X → Perm X → ℝ) :
    ∑ g : Perm X,f (pairRelabel g s) (forceMarked s.1 s.2 t.1 t.2 g)=
      ∑ u∈ambientPairs X k,∑ h∈pairFibre s.1 t.1 s.2 t.2,f u h := by
  rw [marked_image_disintegration src (fun u g => f u (forceMarked s.1 s.2 t.1 t.2 g))]
  apply sum_congr rfl
  intro u hu
  exact forced_marked_fibre_sum s.1 s.2 u.1 u.2 t.1 t.2 (ordered_pair_shape hu dst) (f u)

theorem old_image_forced_count {k : ℕ} {s t : Finset X × Finset X}
    (src : s∈ambientPairs X k) (dst : t∈ambientPairs X k)
    (f : Finset X × Finset X → Perm X → ℕ) :
    ∑ g : Perm X,f (pairRelabel g s) (forceMarked s.1 s.2 t.1 t.2 g)=
      ∑ u∈ambientPairs X k,∑ h∈pairFibre s.1 t.1 s.2 t.2,f u h := by
  exact_mod_cast old_image_forced_sum src dst (fun u h => (f u h:ℝ))

theorem uniform_marked_fibre_size {k : ℕ} {s t : Finset X × Finset X}
    (src : s∈ambientPairs X k) (dst : t∈ambientPairs X k) :
    (ambientPairs X k).card*(pairFibre s.1 t.1 s.2 t.2).card=(Fintype.card X).factorial := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_perm,Nat.cast_id] using
    (old_image_forced_count src dst fun _ _ => 1).symm

#print axioms marked_image_disintegration
#print axioms ordered_pair_shape
#print axioms old_image_forced_sum
#print axioms old_image_forced_count
#print axioms uniform_marked_fibre_size
end
end Erdos722.OddRegularPoisson
