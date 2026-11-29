import Green33PolynomialRootPeriods
import Green33PolynomialDensityFromBlocks
import Green33AbelianDefectCounts

/-! Prescribed prime factors for the signed deficit of a polynomial
size budget. -/
namespace Green33PolynomialBudgets
open Finset Polynomial Green33OrderSieve
open scoped Classical

def gapPrime (A:ℕ[X]) (j p:ℕ):Prop:=p.Prime ∧ Odd p ∧
  ∃ x:ZMod p,(A.eval₂ (Nat.castRingHom _) x)^2+2=j

/-- Every signed gap in a nonconstant size polynomial supplies
arbitrarily thin periodic sieves above any prescribed prime cutoff.
The Moore equality gap is included. -/
theorem polynomial_gap_period (A:ℕ[X]) (positive:0<A.natDegree) (j B:ℕ) {ε:ℝ} (ep:0<ε) :
    ∃ S:Finset ℕ,(∀ p∈S,gapPrime A j p ∧ B<p) ∧ ((period S).totient:ℝ)≤ε*period S := by
  let φ:=Nat.castRingHom ℤ
  let F:ℤ[X]:=(A.map φ)^2+C (2-(j:ℤ))
  have deg:0<F.natDegree:=by
    dsimp [F];rw [natDegree_add_C,natDegree_pow,natDegree_map_eq_of_injective (by exact Nat.cast_injective)]
    omega
  obtain ⟨S,ok,thin⟩:=polynomial_root_period F deg (max B 2) ep
  refine ⟨S,fun p hp=>?_,thin⟩
  obtain ⟨⟨prime,x,root⟩,large⟩:=ok p hp
  refine ⟨⟨prime,prime.odd_of_ne_two (by omega),x,?_⟩,by omega⟩
  change ((A.map φ)^2+C (2-(j:ℤ))).eval₂ (Int.castRingHom (ZMod p)) x=0 at root
  have comp:(Int.castRingHom (ZMod p)).comp φ=Nat.castRingHom _:=Subsingleton.elim ..
  simp only [eval₂_add,eval₂_pow,eval₂_sub,eval₂_natCast,eval₂_ofNat,eval₂_map,comp,map_sub,map_ofNat,map_natCast] at root
  change (A.eval₂ (Nat.castRingHom _) x)^2+(2-(j:ZMod p))=0 at root
  linear_combination root

def gapHit (A:ℕ[X]) (H j n:ℕ):Prop:=∃ q,Green33AbelianDefect.witness H (A.eval n) q ∧ (A.eval n)^2+2=2*q+j

/-- Partition sizes with a fixed gap between witnesses with a selected
prime factor of the group order and a translated set of coprime residues. -/
theorem polynomial_gap_partition (A:ℕ[X]) (H j b V:ℕ) (S:Finset ℕ) (ok:∀ p∈S,gapPrime A j p) :
    ((range V).filter (fun u=>gapHit A H j (b+u))).card ≤
      (∑ p∈S,hitCount (fun H n=>Green33AbelianDefect.occursAt H p (A.eval n)) H b V)+(V/period S+1)*(period S).totient := by
  classical
  let x (p:ℕ):ZMod p:=if hp:p∈S then ((ok p hp).2.2.choose) else 0
  let v (p:ℕ):ℕ:=(-x p).val
  let keep (u:ℕ):Prop:=∀ p∈S,(u:ZMod p)≠x p
  obtain ⟨t,shift⟩:=coprime_shift S (fun p hp=>(ok p hp).1) v keep (by
    intro u good p hp
    let : NeZero p:=⟨(ok p hp).1.ne_zero⟩
    simpa only [v,ZMod.natCast_zmod_val,neg_neg] using good p hp)
  have rest:=shifted_count _ V (b+t) (prod_pos (fun p hp=>(ok p hp).1.pos)) (fun i=>keep (b+i))
    (fun i hi=>by simpa only [period,add_assoc,add_comm,add_left_comm] using shift (b+i) hi)
  let Q (p:ℕ):=(range V).filter (fun u=>Green33AbelianDefect.occursAt H p (A.eval (b+u)))
  have sub:(range V).filter (fun u=>gapHit A H j (b+u))⊆S.biUnion Q∪(range V).filter (fun i=>keep (b+i)):=by
    intro i hi
    obtain ⟨idx,q,w,eq⟩:=mem_filter.mp hi
    by_cases use:∃ p∈S,p∣q
    · obtain ⟨p,hp,dv⟩:=use
      exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨idx,q,w,dv⟩⟩)
    apply mem_union_right _ (mem_filter.mpr ⟨idx,?_⟩)
    intro p hp bad
    have root:(A.eval₂ (Nat.castRingHom (ZMod p)) (x p))^2+2=j:=by
      dsimp [x];rw [dif_pos hp];exact (ok p hp).2.2.choose_spec
    have ev:A.eval₂ (Nat.castRingHom (ZMod p)) ((b+i:ℕ):ZMod p)=((A.eval (b+i):ℕ):ZMod p):=A.eval₂_at_apply (Nat.castRingHom _) (b+i)
    rw [←bad,ev] at root
    have lift:((A.eval (b+i):ℕ):ZMod p)^2+2=2*(q:ZMod p)+j:=by exact_mod_cast congrArg (Nat.cast : ℕ→ZMod p) eq
    have z:((2*q:ℕ):ZMod p)=0:=by push_cast;linear_combination root-lift
    rcases (ok p hp).1.dvd_mul.mp ((ZMod.natCast_eq_zero_iff ..).mp z) with two|dv
    · have same:p=2:=((Nat.dvd_prime Nat.prime_two).mp two).resolve_left (ok p hp).1.ne_one
      exact (by decide : ¬Odd 2) (same ▸ (ok p hp).2.1)
    · exact use ⟨p,hp,dv⟩
  exact (card_le_card sub).trans ((card_union_le ..).trans (add_le_add (card_biUnion_le ..) rest))

#print axioms polynomial_gap_period
#print axioms polynomial_gap_partition
end Green33PolynomialBudgets
