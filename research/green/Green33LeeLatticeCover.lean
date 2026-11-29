import Green33LeeCoverSurplus
import Mathlib.GroupTheory.Index

/-! Radius-two lattice coverings in the integer Lee metric, counted by
dimension at bounded surplus of the Lee ball over the lattice index. -/
namespace Green33AbelianDefect
open Finset Filter
open scoped Pointwise Classical Topology

def leeWeight {n:ℕ} (x:Fin n→ℤ):ℕ:=∑ i,(x i).natAbs

private theorem weight_zero {n:ℕ} {x:Fin n→ℤ} (h:leeWeight x=0):x=0 := by
  funext i
  have le:(x i).natAbs≤leeWeight x := single_le_sum (f:=fun j=>(x j).natAbs)
    (fun _ _=>Nat.zero_le _) (mem_univ i)
  exact Int.natAbs_eq_zero.mp (by omega)

private theorem peel {n:ℕ} {x:Fin n→ℤ} (nz:x≠0) :
    ∃ i:Fin n,∃ a:ℤ,(a=1 ∨ a= -1) ∧ leeWeight (x-Pi.single i a)+1=leeWeight x := by
  classical
  obtain ⟨i,ne⟩:∃ i,x i≠0 := by by_contra! h;exact nz (funext h)
  let a:ℤ:=if 0<x i then 1 else -1
  have diff:(x i-a).natAbs+1=(x i).natAbs := by
    dsimp only [a]
    split_ifs <;> omega
  refine ⟨i,a,by dsimp only [a];split <;> simp,?_⟩
  let w (j:Fin n):=(x j).natAbs
  let v (j:Fin n):=((x-(Pi.single i a:Fin n→ℤ)) j).natAbs
  have eq:(∑ j∈univ.erase i,v j)=∑ j∈univ.erase i,w j := by
    apply sum_congr rfl
    intro j hj
    have neji:j≠i:=ne_of_mem_erase hj
    simp [v,w,Pi.single_eq_of_ne neji]
  have vi:v i+1=w i := by simpa [v,w] using diff
  change (∑ j,v j)+1=∑ j,w j
  rw [←sum_erase_add univ v (mem_univ i),←sum_erase_add univ w (mem_univ i),eq]
  omega

private theorem atom_image {n:ℕ} {G:Type} [AddCommGroup G] [DecidableEq G]
    (φ:(Fin n→ℤ)→+G) (i:Fin n) (a:ℤ) (unit:a=1 ∨ a= -1) :
    φ (Pi.single i a)∈leeOne (fun j=>φ (Pi.single j 1)) := by
  rcases unit with rfl|rfl
  · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  · have neg:(Pi.single i (-1:ℤ):Fin n→ℤ)= -(Pi.single i 1:Fin n→ℤ) := by
      funext j;by_cases e:j=i <;> simp [Pi.single_apply,e]
    rw [neg,map_neg]
    exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))

private theorem radius_one {n:ℕ} {G:Type} [AddCommGroup G] [DecidableEq G]
    (φ:(Fin n→ℤ)→+G) {x:Fin n→ℤ} (small:leeWeight x≤1) :
    φ x∈leeOne (fun j=>φ (Pi.single j 1)) := by
  by_cases z:x=0
  · subst x;rw [map_zero];exact mem_insert_self ..
  obtain ⟨i,a,unit,drop⟩:=peel z
  have rest:=weight_zero (show leeWeight (x-Pi.single i a)=0 by omega)
  rw [sub_eq_zero.mp rest]
  exact atom_image φ i a unit

/-- The image of every integer vector of Lee weight at most two is a
sum of two members of the radius-one image. -/
theorem radius_two_image {n:ℕ} {G:Type} [AddCommGroup G] [DecidableEq G]
    (φ:(Fin n→ℤ)→+G) {x:Fin n→ℤ} (small:leeWeight x≤2) :
    let A:=leeOne (fun j=>φ (Pi.single j 1))
    φ x∈A+A := by
  by_cases z:x=0
  · subst x;rw [map_zero]
    exact mem_add.mpr ⟨0,mem_insert_self ..,0,mem_insert_self ..,zero_add _⟩
  obtain ⟨i,a,unit,drop⟩:=peel z
  exact mem_add.mpr ⟨_,radius_one φ (show leeWeight (x-Pi.single i a)≤1 by omega),
    _,atom_image φ i a unit,by rw [map_sub,sub_add_cancel]⟩

/-- A subgroup of the integer lattice covers by Lee balls of radius two.
Surplus is measured against the index, counted with distinct lattice cosets. -/
def latticeOccurs (t n:ℕ):Prop:=
  ∃ L:AddSubgroup (Fin n→ℤ),Finite ((Fin n→ℤ) ⧸ L) ∧
    (∀ x:Fin n→ℤ,∃ y∈L,leeWeight (x-y)≤2) ∧ 2*n^2+2*n+1≤L.index+t

theorem lattice_implies_lee {t n:ℕ} (h:latticeOccurs t n):leeOccurs t n := by
  classical
  obtain ⟨L,fin,cover,bound⟩:=h
  let G:=(Fin n→ℤ) ⧸ L
  letI:Fintype G:=Fintype.ofFinite _
  let φ:(Fin n→ℤ)→+G:=QuotientAddGroup.mk' L
  let g (i:Fin n):G:=φ (Pi.single i 1)
  refine ⟨G,inferInstance,inferInstance,inferInstance,g,eq_univ_of_forall (fun x=>?_),?_⟩
  · obtain ⟨v,rfl⟩:=QuotientAddGroup.mk'_surjective L x
    obtain ⟨y,hy,small⟩:=cover v
    have m:=radius_two_image φ small
    have z:φ y=0:=(QuotientAddGroup.eq_zero_iff y).mpr hy
    rw [map_sub,z,sub_zero] at m
    exact m
  · simpa only [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card] using bound

noncomputable def latticeCount (t K:ℕ):ℕ:=((range K).filter (latticeOccurs t)).card

/-- For each fixed t, the dimensions admitting an integer lattice
covering of radius two and index at least 2n²+2n+1−t have density zero. -/
theorem lattice_density (t:ℕ):
    Tendsto (fun K:ℕ=>(latticeCount t K:ℝ)/K) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ (lee_density t)
  apply Eventually.of_forall
  intro K
  have raw:latticeCount t K≤leeCount t K := card_le_card
    (fun k hk=>mem_filter.mpr ⟨(mem_filter.mp hk).1,lattice_implies_lee (mem_filter.mp hk).2⟩)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr raw) (Nat.cast_nonneg _)

#print axioms radius_two_image
#print axioms lattice_implies_lee
#print axioms lattice_density
end Green33AbelianDefect
