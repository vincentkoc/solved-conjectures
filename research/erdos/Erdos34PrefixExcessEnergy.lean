import Erdos34PermutationPrefixSums

/-! The total excess of the prefix sums over the increasing permutation is
exactly half of the sum of squared point displacements. -/

open Finset Erdos34PermutationPrefixSums

namespace Erdos34PrefixExcessEnergy

def excess {n : ℕ} (p : Equiv.Perm (Fin n)) (c : Fin (n+1)) : ℤ :=
  prefixSum p c - prefixSum (Equiv.refl _) c

def energy {n : ℕ} (p : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, ((p i).val-(i.val:ℤ))^2

theorem excess_nonneg {n : ℕ} (p : Equiv.Perm (Fin n)) (c : Fin (n+1)) : 0≤excess p c := by
  let T := before c
  let V := T.image p
  let f := fun i : Fin n => ((i.val:ℤ)+1)
  have card : (T\V).card=(V\T).card := card_sdiff_comm (by simp [V,card_image_of_injective _ p.injective])
  have lt (x : Fin n) (hx : x∈T\V) : f x ≤ c.val+1 := by
    have h := (mem_filter.mp (mem_sdiff.mp hx).1).2
    change x.val<c.val at h
    dsimp [f]; omega
  have ge (x : Fin n) (hx : x∈V\T) : (c.val:ℤ)+1 ≤ f x := by
    have h := (mem_sdiff.mp hx).2
    simp only [T,before,mem_filter,mem_univ,true_and] at h
    dsimp [f]; omega
  have h := calc
    ∑ x∈T\V,f x ≤ ∑ _x∈T\V,((c.val:ℤ)+1) := sum_le_sum lt
    _ = ∑ _x∈V\T,((c.val:ℤ)+1) := by simp [card]
    _ ≤ ∑ x∈V\T,f x := sum_le_sum ge
  have eqT := sum_sdiff (inter_subset_left (s₁:=T) (s₂:=V)) (f:=f)
  have eqV := sum_sdiff (inter_subset_right (s₁:=T) (s₂:=V)) (f:=f)
  simp only [sdiff_inter_self_left,sdiff_inter_self_right] at eqT eqV
  have a : (∑ x∈V,f x)=prefixSum p c := by
    dsimp [V,T,f,prefixSum]; rw [sum_image (by exact p.injective.injOn)]
  have b : (∑ x∈T,f x)=prefixSum (Equiv.refl _) c := by simp [T,f,prefixSum]
  unfold excess
  linarith only [h,eqT,eqV,a,b]

theorem total_prefix {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∑ c : Fin (n+1),prefixSum p c = ∑ i : Fin n,((n:ℤ)-i.val)*((p i).val+1:ℤ) := by
  simp_rw [prefixSum,before,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have eq : (univ.filter (fun c : Fin (n+1) => i.val<c.val))=Ioi i.castSucc := by
    ext c; simp [Fin.lt_def]
  rw [←sum_filter,eq,sum_const,Fin.card_Ioi]
  simp [Nat.cast_sub (show i.val≤n by omega)]

theorem energy_identity {n : ℕ} (p : Equiv.Perm (Fin n)) :
    2*(∑ c,excess p c)=energy p := by
  simp only [excess,sum_sub_distrib,total_prefix,Equiv.refl_apply,energy]
  have squares := Equiv.sum_comp p (fun i : Fin n => (i.val:ℤ)^2)
  have linear := Equiv.sum_comp p (fun i : Fin n => (i.val:ℤ))
  have eq : ∀ i : Fin n,
      ((p i).val-(i.val:ℤ))^2=
        2*(((n:ℤ)-i.val)*((p i).val+1:ℤ)-((n:ℤ)-i.val)*(i.val+1:ℤ))+
        ((p i).val:ℤ)^2-(i.val:ℤ)^2-2*n*((p i).val-(i.val:ℤ)) := by
    intro i; ring
  simp_rw [eq]
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,squares,linear]
  ring

end Erdos34PrefixExcessEnergy
