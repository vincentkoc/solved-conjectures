import CunninghamJonesAffineOrbitMarks

/-! A quotient of a cyclic integral autocorrelation has the same scalar
norm. A coefficient constant on a fibre contributes its full fibre sum. -/

namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra Finset Function

noncomputable def compress {N Q : ℕ} (dv : Q∣N) : Cyc ℤ N →+* Cyc ℤ Q :=
  mapDomainRingHom ℤ (ZMod.castHom dv (ZMod Q)).toAddMonoidHom

@[simp] theorem compress_single {N Q : ℕ} (dv : Q∣N) (i : ZMod N) (v : ℤ) :
    compress dv (single i v)=single (ZMod.castHom dv (ZMod Q) i) v := by
  simp [compress,mapDomainRingHom,mapDomain_single]

theorem compress_square_total {N Q : ℕ} [NeZero Q] (dv : Q∣N) (h : Cyc ℤ N)
    (norm : h*scale (-1) h=341^2) : ∑ i, ((compress dv h).coeff i)^2=116281 := by
  have adj : compress dv (scale (-1) h)=scale (-1) (compress dv h) := by
    clear norm
    induction h using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add i b v _ _ ih =>
      simp only [map_add,scale_single,compress_single,neg_one_mul,map_neg,ih]
  apply square_total
  have eq := congrArg (compress dv) norm
  simpa only [map_mul,adj,map_pow,map_ofNat] using eq

theorem compress_coeff {N Q : ℕ} [NeZero N] [NeZero Q] (dv : Q∣N) (h : Cyc ℤ N)
    (z : ZMod N) :
    (compress dv h).coeff (ZMod.castHom dv (ZMod Q) z)=
      ∑ i ∈ univ.filter (fun i => ZMod.castHom dv (ZMod Q) i=ZMod.castHom dv (ZMod Q) z),h.coeff i := by
  classical
  induction h using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add j c v _ _ ih =>
    simp only [map_add,compress_single,coeff_add,Finsupp.add_apply,sum_add_distrib,ih]
    congr 1
    change (Finsupp.single (ZMod.castHom dv (ZMod Q) j) c) _ =
      ∑ i ∈ univ.filter (fun i => ZMod.castHom dv (ZMod Q) i=ZMod.castHom dv (ZMod Q) z),(Finsupp.single j c) i
    simp only [Finsupp.single_apply,Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_univ,true_and]

theorem fibre_card_lower {N Q s : ℕ} [NeZero N] [NeZero Q] (prod : N=Q*s) (dv : Q∣N)
    (z : ZMod N) : s≤(univ.filter (fun i => ZMod.castHom dv (ZMod Q) i=ZMod.castHom dv (ZMod Q) z)).card := by
  classical
  let f (k : Fin s) : ZMod N := z+((Q*k.val:ℕ):ZMod N)
  have inj : Injective f := by
    intro k l e
    have cast : ((Q*k.val:ℕ):ZMod N)=((Q*l.val:ℕ):ZMod N) := add_left_cancel e
    have lt (u : Fin s) : Q*u.val<N := prod ▸ Nat.mul_lt_mul_of_pos_left u.isLt (Nat.pos_of_ne_zero (NeZero.ne Q))
    have same := congrArg ZMod.val cast
    rw [ZMod.val_cast_of_lt (lt k),ZMod.val_cast_of_lt (lt l)] at same
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne Q)) same)
  have sub : univ.image f ⊆ univ.filter (fun i => ZMod.castHom dv (ZMod Q) i=ZMod.castHom dv (ZMod Q) z) := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change ZMod.castHom dv (ZMod Q) (z+((Q*k.val:ℕ):ZMod N))=_
    rw [map_add,map_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  simpa [card_image_of_injective _ inj] using card_le_card sub

#print axioms compress_square_total
#print axioms compress_coeff
#print axioms fibre_card_lower
end CunninghamChain.CyclicJones
