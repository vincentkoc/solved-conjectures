import Green33AnchoredSeedFibers

/-! Transfer a repaired product cover to the exact cyclic modulus. -/
namespace Green33AnchoredRepair
open Finset Green33ApproximateCovers
open scoped Pointwise
variable {M : ℕ+}

theorem cyclic_of_product {s Q l : ℕ} [NeZero Q] (A : Finset (ZMod M))
    (hs : s=A.card.factorial*M.val) (width : s*l+1=Q)
    (B : Finset (ZMod (Q^2) × ZMod M)) (full : B+B=univ) :
    ∃ N:ℕ+, N.val=Q^2*M.val ∧ ∃ D:Finset (ZMod N), D+D=univ ∧ D.card=B.card := by
  have cop : (Q^2).Coprime M.val:=by
    apply Nat.Coprime.pow_left
    have eq : Q=M.val*(A.card.factorial*l)+1:=by rw [←width,hs];ring
    rw [eq,Nat.coprime_mul_left_add_left];simp
  let N:ℕ+:=⟨Q^2*M.val,Nat.mul_pos (pow_pos (NeZero.pos Q) _) M.pos⟩
  let f:ZMod N≃+ZMod (Q^2) × ZMod M:=(ZMod.chineseRemainder cop).toAddEquiv
  refine ⟨N,rfl,B.map f.symm.toEmbedding,eq_univ_of_forall ?_,card_map ..⟩
  intro x
  obtain ⟨a,ha,b,hb,e⟩:=mem_add.mp (show f x∈B+B by rw [full];exact mem_univ _)
  exact mem_add.mpr ⟨_,mem_map.mpr ⟨a,ha,rfl⟩,_,mem_map.mpr ⟨b,hb,rfl⟩,
    by change f.symm a+f.symm b=x;rw [←map_add,e,AddEquiv.symm_apply_apply]⟩

theorem cyclic_lift {s Q l : ℕ} [NeZero Q] (A L : Finset (ZMod M))
    (hs : s=A.card.factorial*M.val) (width : s*l+1=Q)
    (length radix : ZMod M→ℕ) (stride : ZMod M→ZMod (Q^2)) (wide : ∀ a∈A,s+Q≤length a)
    (repair : ∀ z∉strictSums A,∃ a∈A,∃ u∈L,
      a+u=z ∧ 0<radix u ∧ radix u≤length a ∧ stride u=weight s Q (index A a)*(radix u:ZMod (Q^2))) :
    ∃ N:ℕ+, N.val=Q^2*M.val ∧ ∃ B:Finset (ZMod N),B+B=univ ∧
      B.card≤(∑ a∈A,length a)+∑ u∈L,(Q^2/radix u+1) := by
  obtain ⟨P,hp,bound⟩:=product_lift A L hs width length radix stride wide repair
  obtain ⟨N,order,B,full,size⟩:=cyclic_of_product A hs width P hp
  exact ⟨N,order,B,full,size.le.trans bound⟩

#print axioms cyclic_of_product
#print axioms cyclic_lift
end Green33AnchoredRepair
