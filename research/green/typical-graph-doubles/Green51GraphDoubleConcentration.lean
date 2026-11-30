import Green51RandomDerivativeSizes
import Green51GraphDirectionInputs
import Green51SparseSampleInclusion

/-! # Sumset fibres and the size of a random directional image -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51TypicalGraphDoubles
open scoped Classical Pointwise
variable {V X Y : Type*} [Fintype V] [AddCommGroup V] [DecidableEq V]
  [Fintype X] [AddCommGroup X] [Module (ZMod 2) X]
  [Fintype Y] [AddCommGroup Y] [Module (ZMod 2) Y] [DecidableEq Y]

theorem double_as_rows (E : V ≃+ X × Y) (f : X → Y) :
    (sample E.toEquiv f+sample E.toEquiv f).card=∑ a : X, (row_values f a).card := by
  classical
  let slice := fun a : X => (row_values f a).image fun y => E.symm (a,y)
  have eq : sample E.toEquiv f+sample E.toEquiv f=univ.biUnion slice := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,z,hz,rfl⟩ := mem_add.mp hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      refine mem_biUnion.mpr ⟨i+j,mem_univ _,mem_image.mpr ⟨f i+f j,?_,?_⟩⟩
      · exact mem_image.mpr ⟨i,mem_univ _,by rw [←add_assoc,ZModModule.add_self,zero_add]⟩
      · exact E.symm.map_add (i,f i) (j,f j)
    · intro hv
      obtain ⟨a,_,hit⟩ := mem_biUnion.mp hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      have hleft : E.symm (i,f i)∈sample E.toEquiv f := mem_image.mpr ⟨i,mem_univ _,rfl⟩
      have hright : E.symm (i+a,f (i+a))∈sample E.toEquiv f := mem_image.mpr ⟨i+a,mem_univ _,rfl⟩
      have h := add_mem_add hleft hright
      rw [←map_add] at h
      simpa only [Prod.mk_add_mk,←add_assoc,ZModModule.add_self,zero_add] using h
  have disj : (↑(univ:Finset X):Set X).PairwiseDisjoint slice := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨y,_,hy⟩ := mem_image.mp ha
    obtain ⟨z,_,hz⟩ := mem_image.mp hb
    exact ne (congrArg Prod.fst (E.symm.injective (hy.trans hz.symm)))
  rw [eq,card_biUnion disj]
  exact sum_congr rfl fun a _ => card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (E.symm.injective h))

theorem zero_row (f : X → Y) : row_values f 0={0} := by
  simp [row_values,ZModModule.add_self,image_const univ_nonempty]

noncomputable def row_center (q r : ℕ) (a : X) : ℝ := by classical exact if a=0 then 1 else image_center q r

theorem row_first (a : X) (hq : 2≤Fintype.card Y) :
    (∑ f : X → Y, ((row_values f a).card:ℝ))=
      (Fintype.card Y:ℝ)^Fintype.card X*row_center (Fintype.card Y) (Fintype.card X/2) a := by
  classical
  by_cases ha : a=0
  · subst a;simp [zero_row,row_center,Fintype.card_fun]
  obtain ⟨R,E,step,hR⟩ := additive_chart ha
  rw [row_sum (Y:=Y) E step (fun T => (T.card:ℝ)),occupied_mean hq]
  simp only [Fintype.card_coe,Nat.cast_pow,row_center,if_neg ha]
  rw [←hR,Nat.mul_div_cancel _ (by decide : 0<2),pow_mul,pow_two]
  ring

theorem row_variance (a : X) (hq : 2≤Fintype.card Y) :
    (∑ f : X → Y, (((row_values f a).card:ℝ)-row_center (Fintype.card Y) (Fintype.card X/2) a)^2)≤
      (Fintype.card Y:ℝ)^Fintype.card X*Fintype.card Y := by
  classical
  by_cases ha : a=0
  · subst a;simp [zero_row,row_center];positivity
  obtain ⟨R,E,step,hR⟩ := additive_chart ha
  have avg := occupied_variance (I:=↥R) hq
  have half : Fintype.card X/2=Fintype.card ↥R := by simp only [Fintype.card_coe];omega
  rw [row_center,if_neg ha,half,row_sum (Y:=Y) E step (fun T => ((T.card:ℝ)-image_center (Fintype.card Y) (Fintype.card ↥R))^2)]
  refine (mul_le_mul_of_nonneg_left avg (by positivity)).trans_eq ?_
  simp only [Fintype.card_coe,Nat.cast_pow]
  rw [←hR,pow_mul,pow_two]
  ring

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.double_as_rows
#print axioms Green51TypicalGraphDoubles.zero_row
#print axioms Green51TypicalGraphDoubles.row_center
#print axioms Green51TypicalGraphDoubles.row_first
#print axioms Green51TypicalGraphDoubles.row_variance
