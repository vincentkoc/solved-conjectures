import Erdos478SignClosedProducts

/-! # Reduction of finite signed product configurations modulo a large prime -/
namespace Erdos478.SignedProducts.IntegerModels

open Finset
variable {p : ℕ} [Fact p.Prime]

def reduce (D : ℤ) (F : Finset ℤ) : Finset (ZMod p) := F.image fun (n : ℤ) => (n:ZMod p)/(D:ZMod p)

def numerators (E O : Finset ℤ) := (E ×ˢ O).image fun q => q.1*q.2
def signedNumerators (P : Finset ℤ) := P ∪ P.image Neg.neg

theorem reduce_card (D : ℤ) (d : (D:ZMod p)≠0) (F : Finset ℤ) {M : ℤ}
    (bound : ∀ n∈F,|n|≤M) (large : 2*M<(p:ℤ)) : (reduce (p:=p) D F).card=F.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have same : (x:ZMod p)=(y:ZMod p) := (div_left_inj' d).mp eq
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp same
  have lim : |y-x|<(p:ℤ) := calc
    _ ≤ |y|+|x| := abs_sub _ _
    _ ≤ M+M := add_le_add (bound y hy) (bound x hx)
    _ < _ := by linarith
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd dvd lim)).symm

theorem reduce_union (D : ℤ) (E O : Finset ℤ) :
    reduce (p:=p) D E ∪ reduce D O=reduce D (E∪O) := (image_union ..).symm

theorem reduce_signs (D : ℤ) (P : Finset ℤ) : signs (reduce (p:=p) D P)=reduce D (signedNumerators P) := by
  ext z
  rw [mem_signs]
  simp only [reduce,signedNumerators,image_union,mem_union,mem_image]
  constructor
  · rintro (h|⟨x,hx,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨-x,⟨x,hx,rfl⟩,by rw [Int.cast_neg,neg_div,h,neg_neg]⟩
  · rintro (h|⟨_,⟨x,hx,rfl⟩,e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x,hx,by
      rw [Int.cast_neg,neg_div] at e
      rw [←e,neg_neg]⟩

theorem reduce_products (D : ℤ) (E O : Finset ℤ) :
    products (reduce (p:=p) D E) (reduce D O)=reduce (D*D) (numerators E O) := by
  ext z
  simp only [products,reduce,numerators,mem_image,Prod.exists,mem_product,Int.cast_mul]
  constructor
  · rintro ⟨_,_,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,rfl⟩
    exact ⟨x*y,⟨x,y,⟨hx,hy⟩,rfl⟩,by rw [Int.cast_mul,div_mul_div_comm]⟩
  · rintro ⟨_,⟨x,y,⟨hx,hy⟩,rfl⟩,rfl⟩
    exact ⟨_,_,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,by rw [Int.cast_mul,div_mul_div_comm]⟩

theorem reduce_reflected (D : ℤ) (d : (D:ZMod p)≠0) (E O : Finset ℤ)
    (even : ∀ x∈E,∃ y∈E,x*y= -(D*D)) (odd : ∀ x∈O,∃ y∈O,x*y=D*D) :
    Reflected (reduce (p:=p) D E) (reduce D O) := by
  have times (x y : ℤ) : (x:ZMod p)/D*((y:ZMod p)/D)=((x*y:ℤ):ZMod p)/((D*D:ℤ):ZMod p) := by
    rw [div_mul_div_comm,Int.cast_mul,Int.cast_mul]
  constructor
  · intro z h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,xy⟩ := even x hx
    have eq : (x:ZMod p)/D*((y:ZMod p)/D)= -1 := by rw [times,xy]; simp [d]
    have nz : (x:ZMod p)/D≠0 := by intro h; simp [h] at eq
    exact mem_image.mpr ⟨y,hy,calc
      _ = ((x:ZMod p)/D)⁻¹*((x:ZMod p)/D*((y:ZMod p)/D)) := by rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]
      _ = _ := by rw [eq,mul_neg_one]⟩
  · intro z h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,xy⟩ := odd x hx
    have eq : (x:ZMod p)/D*((y:ZMod p)/D)=1 := by rw [times,xy]; simp [d]
    have nz : (x:ZMod p)/D≠0 := by intro h; simp [h] at eq
    exact mem_image.mpr ⟨y,hy,calc
      _ = ((x:ZMod p)/D)⁻¹*((x:ZMod p)/D*((y:ZMod p)/D)) := by rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]
      _ = _ := by rw [eq,mul_one]⟩

#print axioms reduce_card
#print axioms reduce_products
#print axioms reduce_reflected
end Erdos478.SignedProducts.IntegerModels
