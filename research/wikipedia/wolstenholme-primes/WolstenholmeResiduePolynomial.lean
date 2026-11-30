import WolstenholmeCentralCalibration

/-! Reduction of the paired row polynomial modulo the underlying prime. -/
namespace WolstenholmePrime.BinomialRows
open Finset Polynomial

def halfRoot {h : ℕ} (p : ℕ) (i : Fin h) : ZMod p := ((i.val+1:ℕ):ZMod p)^2

private theorem halfRoot_injective {h p : ℕ} [Fact p.Prime] (ph : p=2*h+1) :
    Function.Injective (halfRoot (h:=h) p) := by
  intro i j same
  have bound (i : Fin h) : i.val+1 < p := by omega
  have eq : ((i.val+1:ℕ):ZMod p)^2=((j.val+1:ℕ):ZMod p)^2 := same
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with pos|neg
  · have m := (ZMod.natCast_eq_natCast_iff ..).mp pos
    change (i.val+1)%p=(j.val+1)%p at m
    rw [Nat.mod_eq_of_lt (bound i),Nat.mod_eq_of_lt (bound j)] at m
    exact Fin.ext (by omega)
  · have z : ((i.val+1+(j.val+1):ℕ):ZMod p)=0 := by
      rw [Nat.cast_add,neg,neg_add_cancel]
    have d := (ZMod.natCast_eq_zero_iff ..).mp z
    have := Nat.le_of_dvd (by omega : 0 < i.val+1+(j.val+1)) d
    omega

theorem half_roots_product {h p : ℕ} [Fact p.Prime] (ph : p=2*h+1) (pos : 0<h) :
    (∏ i : Fin h, (X-C (halfRoot p i))) = (X : (ZMod p)[X])^h-C 1 := by
  classical
  have mons (i : Fin h) : (X-C (halfRoot p i)).Monic := monic_X_sub_C _
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ (fun i _ => mons i))
    (monic_X_pow_sub_C 1 pos.ne')
  · apply Finset.prod_dvd_of_coprime (fun i _ j _ ne => pairwise_coprime_X_sub_C (halfRoot_injective ph) ne)
    intro i _
    apply dvd_iff_isRoot.mpr
    have nz : ((i.val+1:ℕ):ZMod p) ≠ 0 := by
      intro z
      have := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff ..).mp z)
      omega
    have e := ZMod.pow_card_sub_one_eq_one nz
    simp only [IsRoot,eval_sub,eval_pow,eval_X,eval_C,halfRoot,← pow_mul,show 2*h=p-1 by omega,e,sub_self]
  · rw [natDegree_X_pow_sub_C,natDegree_prod_of_monic _ _ (fun i _ => mons i)]
    simp

noncomputable def pairPoly (p h : ℕ) : ℤ[X] :=
  ∏ i : Fin h, (X+C (((i.val+1)*(p-(i.val+1)):ℕ):ℤ))

theorem pairPoly_mod {p h : ℕ} [Fact p.Prime] (ph : p=2*h+1) (pos : 0<h) :
    (pairPoly p h).map (Int.castRingHom (ZMod p)) = X^h-C 1 := by
  classical
  rw [← half_roots_product ph pos,pairPoly,Polynomial.map_prod]
  apply prod_congr rfl
  intro i _
  have cast : (Int.castRingHom (ZMod p)) (((i.val+1)*(p-(i.val+1)):ℕ):ℤ) = -halfRoot p i := by
    change ((((i.val+1)*(p-(i.val+1)):ℕ):ℤ):ZMod p)= -halfRoot p i
    rw [Int.cast_natCast]
    simp only [Nat.cast_mul,Nat.cast_sub (show i.val+1≤p by omega),
      ZMod.natCast_self,zero_sub,halfRoot,mul_neg,← sq]
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,cast,C_neg,sub_eq_add_neg]

#print axioms WolstenholmePrime.BinomialRows.half_roots_product
#print axioms WolstenholmePrime.BinomialRows.pairPoly_mod

end WolstenholmePrime.BinomialRows
