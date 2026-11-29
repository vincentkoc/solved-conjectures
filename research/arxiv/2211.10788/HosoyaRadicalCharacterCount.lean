import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Orthogonality counts the relations of a pair of finite translations. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Finset
open scoped Classical
noncomputable section

private theorem root_sum {L : Type*} [Field L] {n : ℕ} {a : L} (h : a^n=1) :
    (∑ i : Fin n,a^i.val) = if a=1 then (n:L) else 0 := by
  split_ifs with eq
  · simp [eq]
  · rw [Fin.sum_univ_eq_sum_range]
    have p := geom_sum_mul a n
    rw [h,sub_self] at p
    exact (mul_eq_zero.mp p).resolve_right (sub_ne_zero.mpr eq)

private theorem character_sum {G L : Type*} [Group G] [Fintype G] [Field L]
    (f : G →* L) : (∑ g : G,f g) = if ∀ g,f g=1 then (Fintype.card G:L) else 0 := by
  split_ifs with tr
  · simp [tr]
  · obtain ⟨h,nh⟩ := not_forall.mp tr
    have perm := Equiv.sum_comp (Equiv.mulLeft h) (fun g => f g)
    change (∑ g : G,f (h*g))=∑ g : G,f g at perm
    simp only [map_mul,←mul_sum] at perm
    exact (mul_eq_zero.mp (show (f h-1)*(∑ g : G,f g)=0 by linear_combination perm)).resolve_left
      (sub_ne_zero.mpr nh)

theorem rectangular_translation_count {G L : Type*} [Group G] [Fintype G] [Field L] [CharZero L]
    (u v : G →* L) {n m : ℕ} (un : ∀ g,u g^n=1) (vn : ∀ g,v g^m=1)
    (faithful : ∀ g,u g=1 → v g=1 → g=1) :
    n*m = Fintype.card G * (univ.filter (fun p : Fin n × Fin m =>
      ∀ g,u g^p.1.val*v g^p.2.val=1)).card := by
  let f := fun (g : G) (p : Fin n × Fin m) => u g^p.1.val*v g^p.2.val
  let good := fun p : Fin n × Fin m => ∀ g,f g p=1
  have rows (g : G) :
      (∑ p : Fin n × Fin m,f g p) = if g=1 then (n:L)*m else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [f,←mul_sum,←sum_mul,root_sum (un g),root_sum (vn g)]
    by_cases e : g=1
    · simp [e]
    · by_cases e1 : u g=1
      · have e2 : v g≠1 := fun h => e (faithful g e1 h)
        simp [e,e1,e2]
      · simp [e,e1]
  have cols (p : Fin n × Fin m) :
      (∑ g : G,f g p) = if good p then (Fintype.card G:L) else 0 := by
    let c : G →* L := (u^p.1.val)*(v^p.2.val)
    exact character_sum c
  have total : ((n*m:ℕ):L) = ((univ.filter good).card:L)*(Fintype.card G:L) := by
    push_cast
    calc
      _ = ∑ g : G,∑ p : Fin n × Fin m,f g p := by simp [rows]
      _ = ∑ p : Fin n × Fin m,∑ g : G,f g p := sum_comm
      _ = _ := by
        simp only [cols]
        rw [←sum_filter good (fun _ => (Fintype.card G:L))]
        simp
  rw [Nat.mul_comm (Fintype.card G)]
  exact_mod_cast total

theorem translation_relation_count {G L : Type*} [Group G] [Fintype G] [Field L] [CharZero L]
    (u v : G →* L) {n : ℕ} (un : ∀ g,u g^n=1) (vn : ∀ g,v g^n=1)
    (faithful : ∀ g,u g=1 → v g=1 → g=1) :
    n^2 = Fintype.card G * (univ.filter (fun p : Fin n × Fin n =>
      ∀ g,u g^p.1.val*v g^p.2.val=1)).card := by
  simpa only [sq] using rectangular_translation_count u v un vn faithful

#print axioms rectangular_translation_count
#print axioms translation_relation_count
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
