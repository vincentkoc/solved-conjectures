import Green51FiniteFactorMenus
import Green51FibreSizeIntervals

/-! # Prescribed row sizes carrying many simultaneous root splittings -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green50Downsets Green51NestedRootSizes Green51PossibleRootFibres
open scoped Classical Pointwise

def Capacity (t k : ℕ) : Prop :=
  ∃ (n : ℕ) (B : Finset (Cube n)) (u : Cube n) (I : Finset ℕ), 2≤n ∧ 0∈B ∧ u≠0 ∧
    B+B=univ.erase u ∧ B.card=k ∧ 2^n≤4*t*k ∧ I.card=t ∧ Menu B u I

def Rich (t k : ℕ) : Prop :=
  ∃ (n : ℕ) (B : Finset (Cube n)) (u : Cube n), 2≤n ∧ 0∈B ∧ u≠0 ∧
    B+B=univ.erase u ∧ B.card=k ∧ t≤(rootSizes B).card ∧ 2^n≤16*max 1 t*k

theorem capacity_pos {t k : ℕ} (cap : Capacity t k) : 0<k := by
  obtain ⟨_,B,_,_,_,z,_,_,sz,_,_,_⟩ := cap
  exact sz ▸ card_pos.mpr ⟨0,z⟩

theorem capacity_one {k : ℕ} (large : 10≤k) : Capacity 1 k := by
  obtain ⟨n,hn,order,B,u,sz,z,nz,hole⟩ := cube_examples (Or.inr (Or.inr large))
  have bound := B.card_le_univ
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,ZMod.card] at bound
  have two : 2≤n := by
    by_contra! h
    obtain rfl : n=1 := by omega
    simp only [pow_one] at bound
    omega
  refine ⟨n,B,u,{1},two,z,nz,hole,sz,by simpa using order,by simp,?_⟩
  intro c hc
  obtain rfl : c=1 := mem_singleton.mp hc
  refine ⟨k,{0},B,by simp,z,by simp,sz,by change (0 : Finset (Cube n))+B=B; exact zero_add _,?_⟩
  have zz : (0 : Cube n)∈B+B := by simpa using add_mem_add z z
  have inc : ({0}:Finset (Cube n)) ⊆ B+B := singleton_subset_iff.mpr zz
  simpa only [singleton_add_singleton,zero_add,union_eq_right.mpr inc] using hole

theorem multiply_capacity {t k : ℕ} (cap : Capacity t k) :
    ∃ L, ∀ m>L, Capacity (2*t) (k*m) ∧ ∀ r, r≤t → t≤2*max 1 r → Rich r (k*m) := by
  obtain ⟨n,B,u,I,hn,z,nz,hole,card,room,ct,menu⟩ := cap
  refine ⟨max k (32*2^n),?_⟩
  intro m hm
  have big : B.card < m := card ▸ (le_max_left ..).trans_lt hm
  obtain ⟨N,T,v,hN,zt,nv,sq,sz,order,all⟩ := multiply_step hn ((le_max_right ..).trans hm.le) z nz hole card
  obtain ⟨J,cj,more⟩ := doubled_menu nz hole menu big all
  have total : 2^N≤8*t*(k*m) := calc
    2^N ≤ 2^n*(2*m) := order
    _ ≤ (4*t*k)*(2*m) := Nat.mul_le_mul_right _ room
    _ = _ := by ring
  refine ⟨⟨N,T,v,J,hN,zt,nv,sq,sz,by nlinarith only [total],cj.trans (congrArg (2*·) ct),more⟩,?_⟩
  intro r rt tr
  refine ⟨N,T,v,hN,zt,nv,sq,sz,rt.trans (ct ▸ lifted_size_count nz hole menu nv sq big (fun a b h => (all a b h).1)),?_⟩
  calc
    2^N ≤ 8*t*(k*m) := total
    _ ≤ 8*(2*max 1 r)*(k*m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ tr)
    _ = _ := by ring

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.Capacity
#print axioms Green51MultiplicativeRootSizes.Rich
#print axioms Green51MultiplicativeRootSizes.capacity_pos
#print axioms Green51MultiplicativeRootSizes.capacity_one
#print axioms Green51MultiplicativeRootSizes.multiply_capacity
