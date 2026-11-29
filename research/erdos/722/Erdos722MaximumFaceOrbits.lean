import Erdos722MarkedCyclicOrbits

/-! A prescribed block with one point removed yields a sharp cyclic packing.
The upper bound only uses disjointness and the existence of a completion of
the marked face in each family. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem face_completion_bound {v : ℕ} (U : Finset (Fin v)) (V : Finset (DesignFamily v))
    (disjoint : Set.Pairwise (V : Set (DesignFamily v)) (fun H J => Disjoint H J)) (extendsFace : ∀ H∈V,∃ x∉U,insert x U∈H) :
    V.card≤v-U.card := by
  have choices (H : V) := extendsFace H.val H.property
  choose x fresh inside using choices
  let key (H : V) : FreePoints U := ⟨x H,fresh H⟩
  have inj : Function.Injective key := by
    intro H J same
    apply Subtype.ext
    by_contra diff
    have eq : x H=x J := congrArg Subtype.val same
    exact disjoint_left.mp (disjoint H.property J.property diff) (inside H) (eq ▸ inside J)
  simpa only [Fintype.card_coe,freePoints_card,Fintype.card_fin] using Fintype.card_le_of_injective key inj

def MaximumFaceOrbit {v : ℕ} (D : DesignFamily v) (U : Finset (Fin v)) (t k : ℕ) : Prop :=
  ∃ e : FreePoints U ≃ ZMod (v-U.card),∃ W : Finset (DesignFamily v),
    W.card=v-U.card ∧ RootedPacking D U W t k ∧ Set.Pairwise (W : Set (DesignFamily v)) (fun H J => Disjoint H J) ∧
    (∀ H∈W,∃ x∉U,insert x U∈H) ∧
    (∀ H,H∈W ↔ ∃ z : ZMod (v-U.card),copyAt D U e z=H) ∧
    ∀ V : Finset (DesignFamily v),Set.Pairwise (V : Set (DesignFamily v)) (fun H J => Disjoint H J) →
      (∀ H∈V,∃ x∉U,insert x U∈H) → V.card≤W.card

theorem maximum_face_orbit {v t k : ℕ} {D : DesignFamily v} (design : D.IsBlockDesign t k)
    (gap : 2*t+2≤k) (room : 6*k≤v) (large : orbitConstant 2 t k<v)
    (orders : ∀ n : ℕ,1<n → n∣v-(k-1) → t-1<n ∧
      ∀ l : ℕ,k-(t-1)≤l → l≤k → ¬n∣l)
    {A : Finset (Fin v)} (inD : A∈D) {x : Fin v} (inA : x∈A) :
    MaximumFaceOrbit D (A.erase x) t k := by
  classical
  let U := A.erase x
  let N := v-U.card
  have ak := design.1 A inD
  have uk : U.card=k-1 := by dsimp [U];rw [card_erase_of_mem inA,ak]
  have npos : 0<N := by dsimp [N];omega
  let : NeZero N := ⟨npos.ne'⟩
  have ext : ¬A⊆U := fun sub => (notMem_erase x A) (sub inA)
  have squared : N*orbitConstant 2 t k<v^2 := by
    rw [pow_two]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le v U.card)).trans_lt
      (Nat.mul_lt_mul_of_pos_left large (by omega))
  have funds := squared.trans_le (Nat.pow_le_pow_right (by omega : 0<v) (by omega : 2≤k-2*t))
  obtain ⟨e,safe⟩ := cyclic_labelling design (by omega) U (by omega) npos (by decide : 0<2)
    (by omega) funds
  have allGood (d : ZMod N) (nonzero : d≠0) : GoodShift D U t d := by
    have divides : addOrderOf d∣N := by simpa using (addOrderOf_dvd_card (x:=d))
    have one : 1<addOrderOf d := by
      have pos := addOrderOf_pos d
      have ne : addOrderOf d≠1 := fun h => nonzero (AddMonoid.addOrderOf_eq_one_iff.mp h)
      omega
    have o := orders _ one (by simpa only [N,uk] using divides)
    refine ⟨o.1,?_⟩
    intro B hB _
    rw [freeBlock_card,design.1 _ hB]
    by_cases eq : B=A
    · subst B
      have sub : U⊆A := erase_subset _ _
      rw [inter_eq_right.mpr sub,uk,show k-(k-1)=1 by omega]
      exact fun dv => one.not_ge (Nat.le_of_dvd (by decide) dv)
    · have small : (B∩U).card<t := by
        by_contra! sz
        obtain ⟨S,h,card⟩ := exists_subset_card_eq sz
        exact eq ((design.2 S card).unique ⟨hB,h.trans inter_subset_left⟩
          ⟨inD,(h.trans inter_subset_right).trans (erase_subset _ _)⟩)
      exact o.2 _ (by omega) (Nat.sub_le ..)
  let R := (univ : Finset (ZMod N))
  obtain ⟨size,pack⟩ := selected_orbit design safe ⟨A,inD,ext⟩ R (mem_univ _) (by
    intro a _ b _ ne
    exact allGood _ (sub_ne_zero.mpr ne))
  let W := R.image (copyAt D U e)
  have count : W.card=N := size.trans (by simp [R,N])
  have empty : inside D U=∅ := filter_eq_empty_iff.mpr (by
    intro B hB sub
    have le := card_le_card sub
    have sz := design.1 B hB
    omega)
  refine ⟨e,W,count,pack,?_,?_,fun _ => by simp [W,R,U],?_⟩
  · intro H hH J hJ ne
    exact disjoint_iff_inter_eq_empty.mpr ((pack.exact_inter _ hH _ hJ ne).trans empty)
  · intro H hH
    obtain ⟨g,fixed,rfl⟩ := pack.labelled _ hH
    have xu : x∉U := notMem_erase _ _
    have out : g x∉U := fun hit => xu (g.injective (fixed _ hit) ▸ hit)
    refine ⟨g x,out,mem_map.mpr ⟨A,inD,?_⟩⟩
    change A.map g.toEmbedding=insert (g x) U
    have onU : U.map g.toEmbedding=U := by
      rw [map_eq_image]
      exact (image_congr (g:=id) fun y hy => fixed y hy).trans image_id
    calc
      _=(insert x U).map g.toEmbedding := congrArg (fun T : Finset (Fin v) => T.map g.toEmbedding)
        (insert_erase inA).symm
      _=_ := by rw [map_insert,onU];rfl
  · intro V disj covers
    exact (face_completion_bound U V disj covers).trans_eq count.symm

#print axioms face_completion_bound
#print axioms MaximumFaceOrbit
#print axioms maximum_face_orbit
end
end Erdos722.CyclicPacking
