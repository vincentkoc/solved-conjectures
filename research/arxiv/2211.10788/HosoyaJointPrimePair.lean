import HosoyaJointAffinePrimeValues

/-! Two positive marginal unit events for the same Hosoya term have only one simultaneous prime witness. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Topology IndexDivisors PrimeGcdAtoms ShiftedGcdLaw CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def first : Test := ⟨1,7,2,1⟩
def second : Test := ⟨2,5,2,1⟩
def pair : Finset Test := {first,second}

private theorem left_unit : (localUnits {first} 12).Nonempty := by
  refine ⟨1,mem_filter.mpr ⟨mem_filter.mpr ⟨by decide,by decide⟩,?_⟩⟩
  intro t ht
  rw [mem_singleton.mp ht]
  change clipped 12 1 7 2 1=1
  rw [at_twelve];decide

private theorem right_unit : (localUnits {second} 12).Nonempty := by
  refine ⟨5,mem_filter.mpr ⟨mem_filter.mpr ⟨by decide,by decide⟩,?_⟩⟩
  intro t ht
  rw [mem_singleton.mp ht]
  change clipped 12 2 5 2 5=1
  rw [at_twelve];decide

theorem pair_local_empty : ¬(localUnits pair 12).Nonempty := by
  rintro ⟨a,ha⟩
  obtain ⟨u,h⟩ := mem_filter.mp ha
  obtain ⟨lt,unit⟩ := mem_filter.mp u
  have l := h first (mem_insert_self ..)
  have r := h second (mem_insert_of_mem (mem_singleton_self _))
  change clipped 12 1 7 2 a=1 at l
  change clipped 12 2 5 2 a=1 at r
  rw [at_twelve] at l r
  have check : ∀ n : Fin 12,n.val.Coprime 12 → localValue 1 7 2 n=1 → localValue 2 5 2 n≠1 := by decide
  exact check ⟨a,mem_range.mp lt⟩ unit l r

private theorem singleton_mass_positive (bv : BombieriVinogradov) {t : Test} (dp : 0<t.d) (eq : t.k=1)
    (u : (localUnits {t} 12).Nonempty) : 0 < mass {t} := by
  apply ((joint_support_iff bv {t} _ (by decide : 0<12) (by decide) _ _).1).mpr u
  · intro i hi
    rw [mem_singleton.mp hi,eq]
    exact ⟨dp,by decide⟩
  · intro q pr le
    have card : (shifts {t}).card≤2 := by
      unfold shifts
      rw [image_singleton]
      exact (card_insert_le ..).trans (by simp)
    have : q=2 := by have := pr.two_le;omega
    rw [this];decide
  · intro i hi
    rw [mem_singleton.mp hi,eq]
    decide

theorem positive_marginals (bv : BombieriVinogradov) : 0 < mass {first} ∧ 0 < mass {second} :=
  ⟨singleton_mass_positive bv (by decide) rfl left_unit,singleton_mass_positive bv (by decide) rfl right_unit⟩

private theorem pair_target {t : Test} (ht : t∈pair) : t.k=1 := by
  rcases mem_insert.mp ht with h|h
  · rw [h];rfl
  · rw [mem_singleton.mp h];rfl

theorem pair_witness_iff {p : ℕ} (pr : p.Prime) : hit pair p ↔ p=3 := by
  constructor
  · intro h
    have dv := exceptional_witness (by decide : 0<12) (by decide) (fun i hi => (pair_target hi) ▸ one_dvd 12)
      pair_local_empty ⟨pr,h⟩
    have tab : ∀ n : Fin 13,n.val.Prime → n.val∣12 → n.val=2 ∨ n.val=3 := by decide
    rcases tab ⟨p,by have := Nat.le_of_dvd (by decide : 0<12) dv;omega⟩ pr dv with eq|eq
    · change p=2 at eq
      subst p
      have bad := h second (mem_insert_of_mem (mem_singleton_self _))
      exact False.elim ((by decide : value 2 5 2 2≠1) bad)
    · exact eq
  · rintro rfl t ht
    rcases mem_insert.mp ht with e|e
    · rw [e];decide
    · rw [mem_singleton.mp e];decide

theorem pair_mass_zero (bv : BombieriVinogradov) : mass pair=0 := by
  have ok : good pair := by
    intro t ht
    rcases mem_insert.mp ht with e|e
    · rw [e];decide
    · rw [mem_singleton.mp e];decide
  have nonneg : 0 ≤ mass pair := ge_of_tendsto' (mass_limit bv pair ok) (by intro x;unfold frequency;positivity)
  apply le_antisymm _ nonneg
  by_contra! pos
  have inf := positive_infinite bv ok pos
  exact inf ((Set.finite_singleton 3).subset (fun p hp => (pair_witness_iff hp.1).mp hp.2))

theorem common_term_composite {p : ℕ} (pr : p.Prime) : ¬(lucasFibonacciSum (9+2*p)).Prime := by
  intro term
  have inc := prime_hits_affine ({1,2}:Finset ℕ) (by decide : 0<2) (b:=9) (by
    intro c hc; simp only [mem_insert,mem_singleton] at hc;rcases hc with rfl|rfl <;> decide) pr term
  have h : hit pair p := by
    intro t ht
    rcases mem_insert.mp ht with e|e
    · rw [e]
      exact inc first (mem_image.mpr ⟨1,mem_insert_self ..,rfl⟩)
    · rw [mem_singleton.mp e]
      exact inc second (mem_image.mpr ⟨2,mem_insert_of_mem (mem_singleton_self _),rfl⟩)
  obtain rfl := (pair_witness_iff pr).mp h
  change Nat.Prime 2817 at term
  norm_num at term

#print axioms pair_local_empty
#print axioms positive_marginals
#print axioms pair_witness_iff
#print axioms pair_mass_zero
#print axioms common_term_composite
end
end Arxiv.«2211.10788».JointPrimeGcd
