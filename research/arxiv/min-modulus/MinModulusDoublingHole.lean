import MinModulusForcedDouble
/-! The residues 2u and 4u cannot both be subset sums of the exterior when 0,u,2u,4u are distinct. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

def represented (A : Finset (G N)) (d : G N) (φ : G N →+ K) (h : K) :=
  ∃ t⊆exterior A {d},φ (subsetSum t)=h

theorem doubling_hole {A : Finset (G N)} (v : IsValidMod A) (ha : 0∈A)
    {d x : G N} (da : d∈A) (xa : x∈A) (order : addOrderOf d=3)
    (φ : G N →+ K) (hd : φ d=0) (three : kernelSize φ=3)
    (h1 : φ x ≠ 0) (h2 : 2 • φ x ≠ 0) (h4 : 4 • φ x ≠ 0)
    (h12 : φ x ≠ 2 • φ x) (h14 : φ x ≠ 4 • φ x) (h24 : 2 • φ x ≠ 4 • φ x) :
    ¬ (represented A d φ (2 • φ x) ∧ represented A d φ (4 • φ x)) := by
  classical
  rintro ⟨⟨s,hs,ss⟩,⟨t,ht,st⟩⟩
  let y := x+x+d
  let z := y+y+d
  have two : φ y=2 • φ x := by simp [y,hd,two_nsmul]
  have four : φ z=4 • φ x := by
    rw [show z=y+y+d from rfl,map_add,hd,add_zero,map_add,two,←two_nsmul,smul_smul] <;> norm_num
  have ex (u : G N) (h : u∈exterior A {d}) : u∈A := mem_of_mem_erase (mem_sdiff.mp h).1
  have ya : y∈A := ex _ (forced_double v ha da xa order φ hd three hs (by simpa only [two_nsmul] using ss) (by simpa only [two_nsmul] using h2))
  have yy : φ y+φ y=4 • φ x := by rw [two,←two_nsmul,smul_smul] <;> norm_num
  have za : z∈A := ex _ (forced_double v ha da ya order φ hd three ht (st.trans yy.symm) (yy ▸ h4))
  have dn : d≠0 := by rintro rfl;simp at order
  have x0 : x≠0 := fun e => h1 (by rw [e,map_zero])
  have y0 : y≠0 := fun e => h2 (by rw [←two,e,map_zero])
  have z0 : z≠0 := fun e => h4 (by rw [←four,e,map_zero])
  have dx : d≠x := fun e => h1 (by rw [←e,hd])
  have dy : d≠y := fun e => h2 (by rw [←two,←e,hd])
  have dz : d≠z := fun e => h4 (by rw [←four,←e,hd])
  have xy : x≠y := fun e => h12 (by rw [←two,e])
  have xz : x≠z := fun e => h14 (by rw [←four,e])
  have yz : y≠z := fun e => h24 (by rw [←two,←four,e])
  let T : Finset (G N) := {0,d,x,y,z}
  have sub : T⊆A := insert_subset ha (insert_subset da (insert_subset xa (insert_subset ya (singleton_subset_iff.mpr za))))
  have c : T.card=5 := by simp [T,dn.symm,x0.symm,y0.symm,z0.symm,dx,dy,dz,xy,xz,yz]
  have sum : subsetSum T=0+d+x+y+z := by
    simp [subsetSum,T,sum_insert,dn.symm,x0.symm,y0.symm,z0.symm,dx,dy,dz,xy,xz,yz,add_assoc]
  have zero := addOrderOf_nsmul_eq_zero d
  rw [order,nsmul_eq_mul] at zero
  apply padded_exchange v sub ha xa ya (r:=3) (s:=2) (by decide) (by omega)
  rw [sum]
  dsimp [z,y]
  push_cast at zero ⊢
  linear_combination zero


theorem scalar_hole {A : Finset (G N)} (v : IsValidMod A) (ha : 0∈A)
    {d x : G N} (da : d∈A) (xa : x∈A) (order : addOrderOf d=3)
    (φ : G N →+ K) (hd : φ d=0) (three : kernelSize φ=3)
    (h3 : 3 • φ x≠0) (h4 : 4 • φ x≠0) :
    ¬ (represented A d φ (2 • φ x) ∧ represented A d φ (4 • φ x)) := by
  have n1 : φ x≠0 := fun e => h4 (by rw [e,nsmul_zero])
  have n2 : 2 • φ x≠0 := by
    intro h
    exact h4 (calc
      4 • φ x = 2 • (2 • φ x) := by rw [smul_smul] <;> norm_num
      _ = 0 := by rw [h,nsmul_zero])
  have h12 : φ x≠2 • φ x := fun eq => n1 (calc
    φ x=2 • φ x-φ x := by abel
    _=0 := sub_eq_zero.mpr eq.symm)
  have h14 : φ x≠4 • φ x := fun eq => h3 (calc
    3 • φ x=4 • φ x-φ x := by abel
    _=0 := sub_eq_zero.mpr eq.symm)
  have h24 : 2 • φ x≠4 • φ x := fun eq => n2 (calc
    2 • φ x=4 • φ x-2 • φ x := by abel
    _=0 := sub_eq_zero.mpr eq.symm)
  exact doubling_hole v ha da xa order φ hd three n1 n2 h4 h12 h14 h24

#print axioms Arxiv.«2607.08366».SubgroupPacking.scalar_hole

#print axioms Arxiv.«2607.08366».SubgroupPacking.doubling_hole
end Arxiv.«2607.08366».SubgroupPacking
