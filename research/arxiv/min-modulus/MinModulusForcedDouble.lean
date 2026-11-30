import MinModulusPaddedExchanges
/-! Representing a doubled exterior point by a projected subset forces its precise lift. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem forced_double {A t : Finset (G N)} (v : IsValidMod A) (ha : 0∈A)
    {d x : G N} (da : d∈A) (xa : x∈A) (order : addOrderOf d=3)
    (φ : G N →+ K) (hd : φ d=0) (three : kernelSize φ=3)
    (sub : t⊆exterior A {d}) (repr : φ (subsetSum t)=φ x+φ x) (nz : φ x+φ x≠0) :
    x+x+d∈exterior A {d} := by
  classical
  let T := insert 0 (insert d t)
  have dn : d≠0 := by rintro rfl;simp at order
  have no0 : 0∉t := fun h => (mem_erase.mp (mem_sdiff.mp (sub h)).1).1 rfl
  have nod : d∉t := fun h => (mem_sdiff.mp (sub h)).2 (mem_singleton_self _)
  have tA : t⊆A := fun _ hx => mem_of_mem_erase (mem_sdiff.mp (sub hx)).1
  have TA : T⊆A := insert_subset ha (insert_subset da tA)
  have h0 : 0∉insert d t := by simp [dn.symm,no0]
  have sz : T.card=t.card+2 := by simp [T,card_insert_of_notMem,h0,nod]
  have wt : subsetSum T=d+subsetSum t := by simp [subsetSum,T,sum_insert,h0,nod]
  have zero : φ (subsetSum t+d-(x+x))=0 := by rw [map_sub,map_add,map_add,repr,hd,add_zero,sub_self]
  have vals := three_kernel_values φ hd order three zero
  have pos : 0<t.card := by
    apply card_pos.mpr
    by_contra! empty
    rw [empty] at repr
    exact nz (by simpa [subsetSum] using repr.symm)
  have no (j : ℕ) (hj : j≤t.card) (value : subsetSum t+d-(x+x)=(j:G N)*d) : False := by
    exact padded_exchange v TA ha xa da (r:=2) (s:=j) (by decide) (by omega) (by rw [wt];push_cast;linear_combination value)
  rcases vals with h|h|h
  · exact (no 0 (Nat.zero_le _) (by simpa using h)).elim
  · exact (no 1 pos (by simpa using h)).elim
  · have one : t.card=1 := by
      by_contra! bad
      exact no 2 (by omega) (by push_cast;rw [two_mul];exact h)
    obtain ⟨y,eq⟩ := card_eq_one.mp one
    have val : subsetSum t=y := by simp [eq,subsetSum]
    rw [val] at h
    have id : x+x+d=y := by linear_combination -h
    rw [id]
    exact sub (by rw [eq]; exact mem_singleton_self y)

#print axioms Arxiv.«2607.08366».SubgroupPacking.forced_double
end Arxiv.«2607.08366».SubgroupPacking
