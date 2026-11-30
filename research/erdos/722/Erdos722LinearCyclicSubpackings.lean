import Erdos722CriticalDirectionAvoidance
import Mathlib.GroupTheory.Perm.Fin

/-! Consecutive powers of one full cycle give a linear interval of disjoint copies. -/
namespace Erdos722.CriticalDirections
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def powerCopy (D : Finset (Finset X)) (f : Perm X) (i : ℕ) : Finset (Finset X) :=
  D.map (f^i).finsetCongr.toEmbedding

omit [Fintype X] [DecidableEq X] in
theorem powerCopy_zero (D : Finset (Finset X)) (f : Perm X) : powerCopy D f 0=D := by
  unfold powerCopy
  rw [pow_zero]
  have e : (1 : Perm X).finsetCongr=Equiv.refl (Finset X) := by
    ext A x
    change x ∈ A.map (Equiv.refl X).toEmbedding ↔ _
    simp
  rw [e]
  exact map_refl

omit [Fintype X] [DecidableEq X] in
private theorem multiply_block (p q : Perm X) (A : Finset X) :
    (A.map p.toEmbedding).map q.toEmbedding=A.map (q*p).toEmbedding := by
  rw [map_map]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem disjoint_consecutive {D : Finset (Finset X)} {f : Perm X} {h : ℕ}
    (away : ∀ n, 0<n → n≤h → ∀ A∈D,∀ B∈D,A.map (f^n).toEmbedding≠B)
    {i j : ℕ} (ij : i<j) (jh : j≤h) : Disjoint (powerCopy D f i) (powerCopy D f j) := by
  apply disjoint_left.mpr
  intro W wi wj
  obtain ⟨A,ha,hit⟩ := mem_map.mp wi
  obtain ⟨B,hb,hit'⟩ := mem_map.mp wj
  apply away (j-i) (by omega) (by omega) B hb A ha
  apply map_injective (f^i).toEmbedding
  rw [multiply_block,←pow_add,show i+(j-i)=j by omega]
  exact hit'.trans hit.symm

theorem free_powers_of_full_cycle (p : Perm X) (cycle : p.IsCycle) (full : p.support=univ)
    {n : ℕ} (positive : 0<n) (short : n<Fintype.card X) (x : X) : (p^n) x≠x := by
  apply mem_support.mp
  have ord : orderOf p=Fintype.card X := by rw [cycle.orderOf,full,card_univ]
  rw [cycle.support_pow_of_pos_of_lt_orderOf positive (by rwa [ord]),full]
  exact mem_univ _

theorem critical_power_interval {r h : ℕ} (hr : 1≤r) (D : Finset (Finset X))
    (u : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (p : Perm X) (cycle : p.IsCycle) (full : p.support=univ)
    (large : orderFloor r≤Fintype.card X) (short : h<Fintype.card X)
    (room : h*directionCost r≤Fintype.card X) :
    ∃ f : Perm X,f.IsCycle ∧ f.support=univ ∧
      ∀ i j : ℕ,i<j → j≤h → Disjoint (powerCopy D f i) (powerCopy D f j) := by
  let S : Finset (Perm X) := (range h).image (fun i => p^(i+1))
  have free (s) (hs : s∈S) (x : X) : s x≠x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    have il := mem_range.mp hi
    exact free_powers_of_full_cycle p cycle full (by omega) (by omega) x
  have bound : S.card≤h := card_image_le.trans_eq (card_range h)
  obtain ⟨g,avoid⟩ := simultaneous_direction_avoidance hr D u thin S free large
    ((Nat.mul_le_mul_right _ bound).trans room)
  let f := g⁻¹*p*(g⁻¹)⁻¹
  have fc : f.IsCycle := cycle.conj
  have fs : f.support=univ := by
    dsimp only [f]
    rw [support_conj,full,map_univ_equiv]
  refine ⟨f,fc,fs,fun i j ij jh => disjoint_consecutive ?_ ij jh⟩
  intro n np nh A ha B hb hit
  have sm : p^n∈S := by
    exact mem_image.mpr ⟨n-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel np]⟩
  apply avoid _ sm A ha B hb
  rw [←hit, multiply_block, multiply_block]
  congr 1
  dsimp only [f]
  rw [conj_pow]
  simp [mul_assoc]

#print axioms powerCopy_zero
#print axioms disjoint_consecutive
#print axioms free_powers_of_full_cycle
#print axioms critical_power_interval
end
end Erdos722.CriticalDirections
