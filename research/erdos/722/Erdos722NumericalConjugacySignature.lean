import Erdos722UnmarkedSubgroupConjugacy
import Erdos722FeasibleSubgroupProfiles
import Mathlib.Data.Fin.Tuple.Sort

/-! # Reading the intrinsic conjugacy signature from the labelled subgroup coordinates -/
namespace Erdos722.ConjugacyCensus
open Equiv Module Finset FourPoint ThreeColourRows SlopeCensus MotionNormalizer
noncomputable section
variable {d : ℕ}

abbrev Signature := ℕ × ℕ × (Fin 3 → ℕ)
def sorted (v : Fin 3 → ℕ) := v ∘ Tuple.sort v
def signature (W : RowSpace d) : Signature :=
  (dim (common W),dim (axisSpan W),sorted fun i => dim (axes W i))

theorem sorted_iff (v w : Fin 3 → ℕ) : sorted v=sorted w ↔ ∃ r : Colour,∀ i,v i=w (r i) := by
  constructor
  · intro h
    let r := (Tuple.sort v).symm.trans (Tuple.sort w)
    refine ⟨r,fun i => ?_⟩
    have k := congrFun h ((Tuple.sort v).symm i)
    change v i=w ((Tuple.sort w) ((Tuple.sort v).symm i))
    simpa only [sorted,Function.comp_apply,Equiv.apply_symm_apply] using k
  · rintro ⟨r,h⟩
    have eq : v=w ∘ r := funext h
    rw [eq]
    exact Tuple.comp_perm_comp_sort_eq_comp_sort

theorem signature_iff (W Z : RowSpace d) : signature W=signature Z ↔ Matches W Z := by
  change (_,_,_)=(_,_,_) ↔ _
  rw [Prod.mk.injEq,Prod.mk.injEq,sorted_iff]
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

def named (k a b c h : ℕ) : Signature := (k,k+(a+b+c-h),sorted ![k+a,k+b,k+c])

theorem signature_of_key (z : Coordinates d) {k a b c h : ℕ} (eq : key z=(k,a,b,c,h)) :
    signature (allRows d z).1=named k a b c h := by
  let K := z.1
  let t := z.2
  let W := (allRows d z).1
  have hk : finrank F K=k := congrArg Prod.fst eq
  obtain ⟨da,db,dc,loss⟩ := (axisKey_eq t a b c h).mp (congrArg Prod.snd eq)
  let A := t.1.1
  let B := t.1.2.1
  let C := t.1.2.2
  have ax := axes_of_lifts K t
  have core : common W=K := (liftedRows K t).2.2
  have raw (i : Fin 3) : dim (axes W i)=(![k+a,k+b,k+c] : Fin 3 → ℕ) i := by
    fin_cases i
    · change finrank F (firstSpace W)=k+a
      rw [show firstSpace W=A.comap K.mkQ from ax.1,lift_rank,da,hk,add_comm]
    · change finrank F (secondSpace W)=k+b
      rw [show secondSpace W=B.comap K.mkQ from ax.2.1,lift_rank,db,hk,add_comm]
    · change finrank F (diagonalSpace W)=k+c
      rw [show diagonalSpace W=C.comap K.mkQ from ax.2.2,lift_rank,dc,hk,add_comm]
  have maps : (axisSpan W).map K.mkQ=A⊔(B⊔C) := by
    change (firstSpace W⊔(secondSpace W⊔diagonalSpace W)).map K.mkQ=_
    rw [Submodule.map_sup,Submodule.map_sup,show firstSpace W=_ from ax.1,
      show secondSpace W=_ from ax.2.1,show diagonalSpace W=_ from ax.2.2]
    have back (S : Submodule F (Plane d ⧸ K)) : (S.comap K.mkQ).map K.mkQ=S :=
      Submodule.map_comap_eq_self (by rw [K.range_mkQ];exact le_top)
    rw [back,back,back]
  have le : K≤axisSpan W := core ▸ (common_le W 0).trans le_sup_left
  have total := TripleEquivalence.quotient_dim le
  rw [maps,hk] at total
  change finrank F A=a at da
  change finrank F B=b at db
  change finrank F C=c at dc
  change a+b+c-finrank F ↥(A⊔(B⊔C))=h at loss
  have cap : finrank F ↥(A⊔(B⊔C))≤a+b+c := calc
    _ ≤ finrank F A+finrank F ↥(B⊔C) := Submodule.finrank_add_le_finrank_add_finrank ..
    _ ≤ finrank F A+(finrank F B+finrank F C) := Nat.add_le_add_left (Submodule.finrank_add_le_finrank_add_finrank ..) _
    _ = _ := by rw [da,db,dc,add_assoc]
  have len : a+b+c-h=finrank F ↥(A⊔(B⊔C)) := by rw [←loss,Nat.sub_sub_self cap]
  have eqSpan : finrank F (axisSpan W)=k+(a+b+c-h) := by rw [len,add_comm];exact total.symm
  have hk' : dim (common W)=k := core ▸ hk
  exact Prod.ext hk' (Prod.ext eqSpan (congrArg sorted (funext raw)))

private theorem frame_pos {n k : ℕ} (h : k≤n) : 0<frameCount n k := by
  apply prod_pos
  intro i _
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (i.isLt.trans_le h))

theorem realizes_key {d k a b c h : ℕ} (ok : k≤d ∧ h≤a ∧ h≤b ∧ h≤c ∧ a+b+c-h≤d-k) :
    ∃ z : Coordinates d,key z=(k,a,b,c,h) := by
  obtain ⟨hk,ha,hb,hc,hs⟩ := ok
  have p := Nat.mul_pos (Nat.mul_pos (frame_pos hk)
    (Nat.mul_pos (frame_pos ha) (Nat.mul_pos (frame_pos hb) (frame_pos hc)))) (frame_pos hs)
  rw [←SlopeLimit.multiplicity_times_bases] at p
  have m : 0<multiplicity d (k,a,b,c,h) := Nat.pos_of_mul_pos_right p
  rw [←key_card] at m
  obtain ⟨⟨z,eq⟩⟩ := (Nat.card_pos_iff.mp m).1
  exact ⟨z,eq⟩

#print axioms signature_iff
#print axioms signature_of_key
#print axioms realizes_key
end
end Erdos722.ConjugacyCensus
