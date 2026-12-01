import GilbreathColumnRecurrence

/-! Quantitative growth of the number of distinct dyadic subsequences in each column. -/
open Finset AutomaticSequence
namespace Gilbreath.ColumnResidues

/-- Distinct residue streams obtained by selecting one class modulo a power of two up to depth e. -/
noncomputable def prefixes {α : Type*} (f : ℕ → α) (e : ℕ) : Finset (ℕ → α) := by
  classical exact (range (e+1)).biUnion fun t => (range (2^t)).image fun r n => f (2^t*n+r)

theorem mem_prefixes {α : Type*} {f y : ℕ → α} {e : ℕ} :
    y ∈ prefixes f e ↔ ∃ t ≤ e, ∃ r < 2^t, y=fun n => f (2^t*n+r) := by
  classical
  simp [prefixes,eq_comm]

private theorem step_mem {f g : Stream} {e : ℕ} (h : g ∈ prefixes f e) {i : ℕ} (hi : i ≤ 1) :
    sectionBit i g ∈ prefixes f (e+1) := by
  obtain ⟨t,ht,r,hr,rfl⟩ := mem_prefixes.mp h
  apply mem_prefixes.mpr
  refine ⟨t+1,by omega,2^t*i+r,?_,?_⟩
  · have ub := Nat.mul_le_mul_left (2^t) hi
    rw [pow_succ]
    omega
  · funext n
    unfold sectionBit
    rw [pow_succ]
    congr 1
    ring

theorem kernel_growth (f : Stream) (nonauto : ¬IsAutomatic 2 f) (e : ℕ) :
    e+1 ≤ (prefixes f e).card := by
  classical
  have self (d : ℕ) : f ∈ prefixes f d :=
    mem_prefixes.mpr ⟨0,Nat.zero_le _,0,by decide,by simp⟩
  induction e with
  | zero => exact card_pos.mpr ⟨_,self 0⟩
  | succ e ih =>
    have sub : prefixes f e ⊆ prefixes f (e+1) := by
      intro y hy
      obtain ⟨t,ht,r,hr,eq⟩ := mem_prefixes.mp hy
      exact mem_prefixes.mpr ⟨t,by omega,r,hr,eq⟩
    have ne : prefixes f e ≠ prefixes f (e+1) := by
      intro eq
      apply nonauto
      apply (finiteKernel_iff f).mp
      refine ⟨↑(prefixes f e),(prefixes f e).finite_toSet,self e,?_⟩
      intro y hy
      exact ⟨eq ▸ step_mem hy (by decide : 0 ≤ 1),eq ▸ step_mem hy (by decide : 1 ≤ 1)⟩
    have := Finset.card_lt_card (ssubset_of_subset_of_ne sub ne)
    omega

theorem original_prefix_count (strings : Erdos427.ShiuTheorem) (density : QuarterDensity)
    (j e : ℕ) : e+1 ≤ (prefixes (fun k => d k (j+1)%4) e).card := by
  classical
  let bin (n : ℕ) := ((n/2 : ℕ) : ZMod 2)
  let f (k : ℕ) := d k (j+1)%4
  let x (k : ℕ) := ((d k (j+1)/2 : ℕ) : ZMod 2)
  have hx (k : ℕ) : x k=bin (f k) := (ZMod.natCast_eq_natCast_iff' ..).mpr (by dsimp [f]; omega)
  have sub : prefixes x e ⊆ (prefixes f e).image (fun g n => bin (g n)) := by
    intro y hy
    obtain ⟨t,ht,r,hr,rfl⟩ := mem_prefixes.mp hy
    exact mem_image.mpr ⟨fun n => f (2^t*n+r),mem_prefixes.mpr ⟨t,ht,r,hr,rfl⟩,
      funext (fun n => (hx _).symm)⟩
  exact (kernel_growth x (column_not_automatic strings density j) e).trans
    ((card_le_card sub).trans card_image_le)

#print axioms Gilbreath.ColumnResidues.kernel_growth
#print axioms Gilbreath.ColumnResidues.original_prefix_count
end Gilbreath.ColumnResidues
