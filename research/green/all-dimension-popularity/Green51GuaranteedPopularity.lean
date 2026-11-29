import Green51AllDimensionAddressBound
import Green51SharpLogPopularity

/-! # The guaranteed minimum ordered representation count in a linear subspace -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51PopularHyperplanes Green53ParityThreshold Module
open scoped Classical
namespace Green51UnevenAddresses

def permits (n b m : ℕ) : Prop := ∀ A : Finset (Cube n), 2^n≤2*A.card →
    ∃ H : Submodule F (Cube n), n≤finrank F H+b ∧ ∀ z∈H, m≤(representatives A z).card

noncomputable def levels (n b : ℕ) : Finset ℕ := (range (2^n+1)).filter (permits n b)

theorem zero_level (n b : ℕ) : 0∈levels n b := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.zero_lt_succ _),fun A _ => ⟨⊤,?_,fun _ _ => Nat.zero_le _⟩⟩
  simp [Cube]

noncomputable def value (n b : ℕ) := (levels n b).max' ⟨_,zero_level n b⟩

theorem at_value (n b : ℕ) : permits n b (value n b) :=
  (mem_filter.mp (max'_mem (levels n b) _)).2

theorem greatest {n b m : ℕ} (h : permits n b m) : m≤value n b := by
  let A : Finset (Cube n) := univ
  have card : A.card=2^n := by simp [A,Cube]
  obtain ⟨H,_,rank⟩ := h A (by rw [card]; omega)
  have bound := (rank 0 H.zero_mem).trans (card_le_card (filter_subset _ A))
  apply le_max'
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩

theorem lower_value {n : ℕ} (hn : 32≤n) : 2^n≤2*(n+1-Nat.log 2 n)*value n 1 := by
  by_contra! small
  have bad : permits n 1 (value n 1+1) := by
    intro A hA
    obtain ⟨H,sub,dim⟩ := logarithmic_hyperplane (m:=value n 1) hn A hA (by nlinarith only [small])
    exact ⟨H,dim,fun z hz => (mem_filter.mp (sub hz)).2⟩
  have imp := greatest bad
  omega

theorem upper_value {n : ℕ} (hn : 32≤n) (b : ℕ) :
    2*(n-2*Nat.clog 2 n-1)*value n b≤b*2^n := by
  obtain ⟨A,half,bad⟩ := every_dimension hn
  obtain ⟨H,dim,rich⟩ := at_value n b A half.ge
  obtain ⟨z,hz,small⟩ := bad H b dim
  exact (Nat.mul_le_mul_left _ (rich z hz)).trans small

end Green51UnevenAddresses

#print axioms Green51UnevenAddresses.permits
#print axioms Green51UnevenAddresses.levels
#print axioms Green51UnevenAddresses.zero_level
#print axioms Green51UnevenAddresses.value
#print axioms Green51UnevenAddresses.at_value
#print axioms Green51UnevenAddresses.greatest
#print axioms Green51UnevenAddresses.lower_value
#print axioms Green51UnevenAddresses.upper_value
