import Erdos722BarycentricFibreCoordinates
import Erdos722BlockwiseFibreCoordinates
import Erdos722ThreeSiteFibreInterpolation

/-! # Covering an affine basis by the minimum number of transversal triples -/
namespace Erdos722.RigidityDistance
open Finset QuadCompletion QuadSwitch FourPoint PathTransport MaximalMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def tripleCount (d : ℕ) := (d+3)/3

private def key (hd : 3≤d) (q : Fin (tripleCount d)) (j : Fin 3) : Fin (d+1) :=
  (⟨3*q.val,by have h := q.isLt; unfold tripleCount at h; omega⟩ : Fin (d+1))+
    j.castLE (by omega)

private theorem key_inj (hd : 3≤d) (q : Fin (tripleCount d)) : Function.Injective (key hd q) := by
  intro i j e
  apply Fin.ext
  have eq : i.castLE (show 3≤d+1 by omega)=j.castLE (show 3≤d+1 by omega) := add_left_cancel e
  exact congrArg (fun x : Fin (d+1) => x.val) eq

private theorem keys_cover (hd : 3≤d) (i : Fin (d+1)) :
    ∃ q j, key hd q j=i ∧ q.val=i.val/3 := by
  have lim := i.isLt
  let q : Fin (tripleCount d) := ⟨i.val/3,by unfold tripleCount;omega⟩
  let j : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
  refine ⟨q,j,Fin.ext ?_,rfl⟩
  change (3*(i.val/3)+i.val%3)%(d+1)=i.val
  rw [Nat.div_add_mod,Nat.mod_eq_of_lt lim]

private def site (hd : 3≤d) (q : Fin (tripleCount d)) (j : Fin 3) : Cube d :=
  mark (finSuccEquiv d (key hd q j))

private theorem marks_inj : Function.Injective (mark (d:=d)) := by
  intro i j e
  by_contra ne
  have h := congrArg (bit i) e
  simp [bit_mark,ne] at h

private theorem block_mem (Q : Rule (Cube d)) (x : Fin 3 → Cube d) (inj : Function.Injective x) :
    baseQuad Q (x 0) (x 1) (x 2)∈Q.blocks := by
  have ij := inj.ne (by decide : (0:Fin 3)≠1)
  have ik := inj.ne (by decide : (0:Fin 3)≠2)
  have jk := inj.ne (by decide : (1:Fin 3)≠2)
  have three := card_triple_eq_three_iff.mpr ⟨ij,ik,jk⟩
  obtain ⟨B,⟨hb,sub⟩,_⟩ := Q.isBlockDesign.2 _ three
  have inside := ((Q.mem_blocks B).mp hb).2 (x 0) (sub (by simp)) (x 1) (sub (by simp)) (x 2) (sub (by simp))
  have sz : (baseQuad Q (x 0) (x 1) (x 2)).card=4 := by
    rw [baseQuad,card_insert_of_notMem (Q.fresh ij ik jk),three]
  have eq : baseQuad Q (x 0) (x 1) (x 2)=B := eq_of_subset_of_card_le (insert_subset inside sub)
    (by rw [sz,Q.isBlockDesign.1 B hb])
  rwa [eq]

private def face (hd : 3≤d) (q : Fin (tripleCount d)) : (cubeRule d).blocks :=
  ⟨baseQuad _ (site hd q 0) (site hd q 1) (site hd q 2),
   block_mem _ _ (marks_inj.comp ((finSuccEquiv d).injective.comp (key_inj hd q)))⟩

def cover (hd : 3≤d) : Finset (cubeRule d).blocks := univ.image (face hd)

theorem cover_card (hd : 3≤d) : (cover hd).card≤tripleCount d := by
  simpa only [cover,card_univ,Fintype.card_fin] using card_image_le (s:=univ) (f:=face hd)

theorem cover_mark (hd : 3≤d) (i : Option (Fin d)) : ∃ B∈cover hd,mark i∈B.val := by
  obtain ⟨q,j,eq,_⟩ := keys_cover hd ((finSuccEquiv d).symm i)
  have atSite : site hd q j=mark i := by rw [site,eq,Equiv.apply_symm_apply]
  refine ⟨face hd q,mem_image_of_mem _ (mem_univ _),?_⟩
  rw [←atSite]
  fin_cases j <;> simp [face,baseQuad]

/-- Select just the first k triples in the same ordered cover. -/
def front (hd : 3≤d) (k : ℕ) : Finset (cubeRule d).blocks :=
  (univ.filter (fun q : Fin (tripleCount d) => q.val<k)).image (face hd)

theorem front_subset (hd : 3≤d) (k : ℕ) : front hd k⊆cover hd :=
  image_subset_image (filter_subset ..)

theorem front_card (hd : 3≤d) (k : ℕ) : (front hd k).card≤k := by
  let A := univ.filter (fun q : Fin (tripleCount d) => q.val<k)
  have inc : A.image Fin.val⊆range k := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (mem_filter.mp hq).2
  have size := card_le_card inc
  rw [card_image_of_injective _ Fin.val_injective,card_range] at size
  exact (card_image_le (s:=A) (f:=face hd)).trans size

theorem front_mark (hd : 3≤d) (k : ℕ) (i : Fin (d+1)) (hi : i.val<3*k) :
    ∃ B∈front hd k,mark (finSuccEquiv d i)∈B.val := by
  obtain ⟨q,j,eq,idx⟩ := keys_cover hd i
  have index : q.val<k := by omega
  have pos : site hd q j=mark (finSuccEquiv d i) := by rw [site,eq]
  refine ⟨face hd q,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,index⟩),?_⟩
  rw [←pos]
  fin_cases j <;> simp [face,baseQuad]

private theorem room (hd : 3≤d) : d+1+tripleCount d<2^d := by
  unfold tripleCount
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];omega

theorem clear_point (hd : 3≤d) : ∃ o : Cube d,∀ B∈cover hd,o∉B.val := by
  let A := univ.image (mark (d:=d))
  let extra (q : Fin (tripleCount d)) := (cubeRule d).complete (site hd q 0) (site hd q 1) (site hd q 2)
  let C := univ.image extra
  have sa : A.card≤d+1 := by
    simpa only [A,card_univ,Fintype.card_option,Fintype.card_fin] using card_image_le (s:=univ) (f:=mark (d:=d))
  have sc : C.card≤tripleCount d := by
    simpa only [C,card_univ,Fintype.card_fin] using card_image_le (s:=univ) (f:=extra)
  have small := ((card_union_le A C).trans (Nat.add_le_add sa sc)).trans_lt (room hd)
  have miss : ∃ o : Cube d,o∉A∪C := by
    by_contra! all
    have eq : A∪C=univ := eq_univ_of_forall all
    simp [eq,Cube] at small
  obtain ⟨o,ho⟩ := miss
  refine ⟨o,?_⟩
  intro B hb h
  obtain ⟨q,_,rfl⟩ := mem_image.mp hb
  change o∈insert (extra q) {site hd q 0,site hd q 1,site hd q 2} at h
  rcases mem_insert.mp h with rfl|h
  · exact ho (mem_union_right _ (mem_image_of_mem _ (mem_univ q)))
  · have markMem (j : Fin 3) : site hd q j∈A := mem_image_of_mem _ (mem_univ _)
    simp only [mem_insert,mem_singleton] at h
    exact ho (mem_union_left _ (h.elim (fun e => e ▸ markMem 0)
      (fun h => h.elim (fun e => e ▸ markMem 1) (fun e => e ▸ markMem 2))))

#print axioms cover_card
#print axioms cover_mark
#print axioms clear_point
end
end Erdos722.RigidityDistance
