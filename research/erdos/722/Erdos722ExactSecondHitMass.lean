import Erdos722FiveIntersectionDegrees

/-! Conditional pair probabilities, summed over every other source block. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv BlockRefinements
noncomputable section

def shell5 (v i : ℕ) := (5:ℕ).choose i*(v-5).choose (5-i)

theorem shell5_pos {v i : ℕ} (large : 10≤v) (small : i<3) : 0<shell5 v i :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

def secondFactor (v : ℕ) : ℝ := 1+∑ i∈range 3,(degree5 v i)^2/shell5 v i

theorem two_hits {v : ℕ} (large : 10≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) {A B : Finset (Fin v)}
    (ha : A∈D) (hb : B∈D) {i : ℕ} (small : i<3) (rank : (B∩A).card=i) :
    ((blockHit T A∩blockHit T B).card:ℝ)=(blockHit T A).card*degree5 v i/shell5 v i := by
  let c := (neighbors D A i).card
  have deg : (c:ℝ)=degree5 v i := five_degrees large d ha small
  have reg (C : Finset (Fin v)) (hc : C∈T) : (neighbors T C i).card=c :=
    Nat.cast_inj.mp ((five_degrees large t hc small).trans deg.symm)
  have eq := pair_hit_count T t.1 (d.1 A ha) (d.1 B hb) rank reg
  rw [Fintype.card_fin] at eq
  change shell5 v i*_= _*c at eq
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (shell5_pos large small).ne'),←deg,mul_comm _ (shell5 v i:ℝ)]
  exact_mod_cast eq

theorem pair_row {v : ℕ} (large : 10≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) {A : Finset (Fin v)} (ha : A∈D) :
    ∑ B∈D,((blockHit T A∩blockHit T B).card:ℝ)=(blockHit T A).card*secondFactor v := by
  let h : ℝ := (blockHit T A).card
  have cell (i : ℕ) (hi : i∈range 3) :
      (∑ B∈neighbors D A i,((blockHit T A∩blockHit T B).card:ℝ))=h*((degree5 v i)^2/shell5 v i) := by
    have per (B : Finset (Fin v)) (mem : B∈neighbors D A i) :
        ((blockHit T A∩blockHit T B).card:ℝ)=h*degree5 v i/shell5 v i := by
      obtain ⟨hb,rk⟩ := mem_filter.mp mem
      exact two_hits large d t ha hb (mem_range.mp hi) rk
    rw [sum_congr rfl per,sum_const,nsmul_eq_mul,five_degrees large d ha (mem_range.mp hi)]
    ring
  rw [triple_partition d (by decide) ha,inter_self,sum_congr rfl cell,←mul_sum]
  change h+h*_=h*(1+_)
  ring

#print axioms shell5
#print axioms shell5_pos
#print axioms secondFactor
#print axioms two_hits
#print axioms pair_row
end
end Erdos722.GlobalOverlap
