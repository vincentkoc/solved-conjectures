import Green53LocalParityRows

/-! # Weighted subsets of binary characters with a prescribed sum -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Green53SparseFrameReadings
open scoped Classical
variable {J : Type*} [Fintype J]
abbrev V (J : Type*) := J → F

noncomputable def subsets (A : Finset (V J)) (s : V J) :=
  A.powerset.filter fun T => ∑ r∈T,r = s

noncomputable def mass (A : Finset (V J)) (s : V J) (w : ℝ) :=
  ∑ T∈subsets A s,w^T.card

theorem mass_nonneg (A : Finset (V J)) (s : V J) {w : ℝ} (hw : 0≤w) : 0 ≤ mass A s w :=
  sum_nonneg fun _ _ => pow_nonneg hw _

theorem zero_mono {A B : Finset (V J)} (ab : A⊆B) {w : ℝ} (hw : 0≤w) :
    mass A 0 w ≤ mass B 0 w := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro T ht
    obtain ⟨inA,eq⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp inA).trans ab),eq⟩
  · intro _ _ _
    positivity

theorem without_mass (A : Finset (V J)) (s r : V J) (w : ℝ) :
    ∑ T∈(subsets A s).filter (fun T => r∉T),w^T.card = mass (A.erase r) s w := by
  classical
  unfold mass
  congr 1
  ext T
  simp only [subsets,mem_filter,mem_powerset]
  constructor
  · rintro ⟨⟨h,e⟩,n⟩
    exact ⟨fun x hx => mem_erase.mpr ⟨fun same => n (same ▸ hx),h hx⟩,e⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨h.trans (erase_subset _ _),e⟩,fun hr => (mem_erase.mp (h hr)).1 rfl⟩

theorem with_mass (A : Finset (V J)) (s r : V J) (hr : r∈A) (w : ℝ) :
    ∑ T∈(subsets A s).filter (fun T => r∈T),w^T.card = w*mass (A.erase r) (s+r) w := by
  classical
  unfold mass
  rw [mul_sum]
  refine sum_bij' (fun T _ => T.erase r) (fun T _ => insert r T) ?_ ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨u,rt⟩ := mem_filter.mp ht
    obtain ⟨sub,st⟩ := mem_filter.mp u
    refine mem_filter.mpr ⟨mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp sub)),?_⟩
    have e := sum_erase_add T (fun z => z) rt
    rw [st] at e
    rw [←e,add_assoc,ZModModule.add_self,add_zero]
  · intro T ht
    obtain ⟨sub,e⟩ := mem_filter.mp ht
    have sub' := mem_powerset.mp sub
    have nr : r∉T := fun hr => (mem_erase.mp (sub' hr)).1 rfl
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hr (sub'.trans (erase_subset _ _))),?_⟩,mem_insert_self _ _⟩
    rw [sum_insert nr,e,add_comm r (s+r),add_assoc,ZModModule.add_self,add_zero]
  · intro T ht
    exact insert_erase (mem_filter.mp ht).2
  · intro T ht
    apply erase_insert
    exact fun hr => (mem_erase.mp ((mem_powerset.mp (mem_filter.mp ht).1) hr)).1 rfl
  · intro T ht
    rw [←card_erase_add_one (mem_filter.mp ht).2,pow_succ,mul_comm]

theorem insert_mass (A : Finset (V J)) (s r : V J) (hr : r∉A) (w : ℝ) :
    mass (insert r A) s w = mass A s w + w*mass A (s+r) w := by
  classical
  have split := sum_filter_add_sum_filter_not (subsets (insert r A) s) (fun T => r∈T) (fun T => w^T.card)
  rw [with_mass _ _ _ (mem_insert_self _ _),without_mass,erase_insert hr] at split
  exact split.symm.trans (add_comm _ _)
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.subsets
#print axioms Green53WalshSyndromeCounts.mass
#print axioms Green53WalshSyndromeCounts.mass_nonneg
#print axioms Green53WalshSyndromeCounts.zero_mono
#print axioms Green53WalshSyndromeCounts.without_mass
#print axioms Green53WalshSyndromeCounts.with_mass
#print axioms Green53WalshSyndromeCounts.insert_mass
