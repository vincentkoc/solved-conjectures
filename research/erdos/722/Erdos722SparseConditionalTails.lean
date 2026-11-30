import Erdos722PartialSourceSphereBounds
import Erdos722NewCommonBlockExposure

/-! Finite conditional overlap bounds for an asymmetric pair of uniform block families. -/
namespace Erdos722.SparseTarget
open Finset Equiv GlobalOverlap PoissonOverlap
open scoped Classical
noncomputable section

theorem sparse_rank_decay {v r k i l C : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (target : ∀ B∈T,B.card=k) {A B : Finset (Fin v)} (a : A∈D) (b : B∈T)
    (ir : i≤r) (room : r+l≤k) (large : 4*k≤v)
    (bound : (neighbors T B i).card ≤ C*v^(k-r-l)) :
    v^l*(∑ g∈imageFibre A B,(neighbors (winners D T g) B i).card) ≤
      C*(2^(k-i)*(k-i).factorial)*(imageFibre A B).card := by
  let u := k.choose i
  let m := (v-k).choose (k-i)
  let c := 2^(k-i)*(k-i).factorial
  let f := (imageFibre A B).card
  let x := (neighbors D A i).card
  let y := (neighbors T B i).card
  let z := ∑ g∈imageFibre A B,(neighbors (winners D T g) B i).card
  have law : u*m*z=x*y*f := by
    simpa only [u,m,z,x,y,f,Fintype.card_fin] using conditioned_common_rank (A:=A) uniform target (target B b) i
  have hx : x≤u*v^(r-i) := by
    simpa only [x,u,Fintype.card_fin] using partial_rank_choices uniform thin ir (by omega : r≤k) a
  have scale : v^l*v^(r-i)*v^(k-r-l)=v^(k-i) := by rw [←pow_add,←pow_add];congr 1;omega
  have cap : v^(k-i)≤c*m := sphere_denominator large
  have pos : 0<u*m := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  change v^l*z≤C*c*f
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = v^l*(u*m*z) := by ring
    _ = v^l*(x*y*f) := by rw [law]
    _ ≤ v^l*((u*v^(r-i))*(C*v^(k-r-l))*f) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx bound))
    _ = (u*C)*(v^l*v^(r-i)*v^(k-r-l))*f := by ring
    _ ≤ (u*C)*(c*m)*f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale.le.trans cap))
    _ = _ := by ring

theorem source_tail_partition {v r k : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    {A B : Finset (Fin v)} (a : A∈D) (g : Perm (Fin v)) (im : A.map g.toEmbedding=B)
    (rk : r≤k) (lo : ℕ) :
    (rankTail (winners D T g) B lo).card =
      ∑ i∈Ico lo r,(neighbors (winners D T g) B i).card := by
  let W := winners D T g
  have inside (H) (hH : H∈rankTail W B lo) : (H∩B).card∈Ico lo r := by
    obtain ⟨mem,low⟩ := mem_filter.mp hH
    obtain ⟨ne,win⟩ := mem_erase.mp mem
    obtain ⟨P,p,rfl⟩ := mem_image.mp (mem_inter.mp win).1
    refine mem_Ico.mpr ⟨low,?_⟩
    have diff : P≠A := fun eq => ne (eq ▸ im)
    rw [←im,←map_inter,card_map]
    exact thin P p A a diff
  rw [card_eq_sum_card_fiberwise inside]
  apply sum_congr rfl
  intro i hi
  apply congrArg card
  ext H
  constructor
  · intro h
    obtain ⟨mem,rank⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp mem).1).2,rank⟩
  · intro h
    obtain ⟨win,rank⟩ := mem_filter.mp h
    have sb : B.card=k := by rw [←im,card_map,uniform A a]
    have ne : H≠B := by
      rintro rfl
      rw [inter_self,sb] at rank
      have lt := (mem_Ico.mp hi).2
      omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,win⟩,rank.symm ▸ (mem_Ico.mp hi).1⟩,rank⟩

def tailScale (k lo r : ℕ) := ∑ i∈Ico lo r, 2^(k-i)*(k-i).factorial

theorem sparse_tail_decay {v r k l lo C : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (target : ∀ B∈T,B.card=k) {A B : Finset (Fin v)} (a : A∈D) (b : B∈T)
    (room : r+l≤k) (large : 4*k≤v)
    (bounds : ∀ i∈Ico lo r,(neighbors T B i).card ≤ C*v^(k-r-l)) :
    v^l*(∑ g∈imageFibre A B,(rankTail (winners D T g) B lo).card) ≤
      C*tailScale k lo r*(imageFibre A B).card := by
  have row (g) (hg : g∈imageFibre A B) :=
    source_tail_partition (T:=T) uniform thin a g (mem_filter.mp hg).2 (by omega) lo
  rw [sum_congr rfl row,sum_comm,mul_sum]
  calc
    _ ≤ ∑ i∈Ico lo r,C*(2^(k-i)*(k-i).factorial)*(imageFibre A B).card := by
      exact sum_le_sum fun i hi => sparse_rank_decay uniform thin target a b (mem_Ico.mp hi).2.le
        room large (bounds i hi)
    _ = _ := by rw [←sum_mul,←mul_sum,tailScale]

theorem sparse_tail_all {v r k C : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (target : ∀ B∈T,B.card=k) {A B : Finset (Fin v)} (a : A∈D) (b : B∈T)
    (rk : r≤k) (large : 4*k≤v) (total : T.card≤C*v^(k-r)) :
    (∑ g∈imageFibre A B,((winners D T g).erase B).card) ≤ C*tailScale k 0 r*(imageFibre A B).card := by
  have bounds (i) (_ : i∈Ico 0 r) : (neighbors T B i).card ≤ C*v^(k-r-0) :=
    (card_filter_le ..).trans total
  simpa [rankTail] using sparse_tail_decay uniform thin target a b (l:=0) rk large bounds

theorem sparse_tail_touch {v r k C : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (target : ∀ B∈T,B.card=k) {A B : Finset (Fin v)} (a : A∈D) (b : B∈T)
    (rk : r<k) (large : 4*k≤v) (degrees : ∀ x,pointLoad T x≤C*v^(k-r-1)) :
    v*(∑ g∈imageFibre A B,(touching B ((winners D T g).erase B)).card) ≤
      (k*C)*tailScale k 1 r*(imageFibre A B).card := by
  have bounds (i) (hi : i∈Ico 1 r) : (neighbors T B i).card ≤ (k*C)*v^(k-r-1) := by
    simpa [target B b,mul_assoc] using rank_target_cap degrees B (mem_Ico.mp hi).1
  simpa [rank_one_touching] using sparse_tail_decay uniform thin target a b (l:=1) rk large bounds

#print axioms sparse_tail_decay
#print axioms sparse_tail_all
#print axioms sparse_tail_touch

#print axioms sparse_rank_decay
#print axioms source_tail_partition
end
end Erdos722.SparseTarget
