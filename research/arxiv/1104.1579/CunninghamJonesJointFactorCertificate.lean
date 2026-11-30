import CunninghamJonesOrderingPullbacks
import CunninghamJonesJointPowerRank
import CunninghamJonesIntegralBankFactors
import CunninghamJonesOrderingFactorBounds
import CunninghamJonesPrimitiveOrderingFactors

/-! One rational-coefficient factor has degree equal to the common splitting field on every power cover. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy JonesOrdering
noncomputable section

theorem small_joint_factor {n M : ℕ} (hn : 0<n) (A : Finset ℕ)
    (mon : (resolvent (A.card*n) M (shiftedBank n A)).Monic)
    (pos : 0<(resolvent (A.card*n) M (shiftedBank n A)).natDegree) :
    ∃ H : ℚ[X][X], H.Monic ∧ H∣resolvent (A.card*n) M (shiftedBank n A) ∧
      0<H.natDegree ∧ H.natDegree≤n.factorial^A.card := by
  obtain ⟨H,mh,dv,hp,ir⟩ := fraction_factor mon pos
  let j := algebraMap ℚ[X] (RatFunc ℚ)
  obtain ⟨mf,df,upper⟩ := mapped_bank_bounds j hn A
  have divis : H.map j∣(resolvent (A.card*n) M (shiftedBank n A)).map j :=
    _root_.map_dvd (Polynomial.mapRingHom j) dv
  have mr := mon.map j
  rw [resolvent_map] at mr divis
  have bound := ordering_factor_degree_le mf df mr ir divis
  exact ⟨H,mh,dv,hp,(mh.natDegree_map j) ▸ bound.trans upper⟩

theorem joint_factor_certificate {n : ℕ} (hn : 1<n) (A : Finset ℕ) (nonempty : A.Nonempty) :
    ∃ (M : ℕ) (H : ℚ[X][X]), M≤(A.card*n)*((A.card*n).factorial)^2 ∧ H.Monic ∧
      H∣resolvent (A.card*n) M (shiftedBank n A) ∧ (resolvent (A.card*n) M (shiftedBank n A)).Monic ∧
      H.natDegree=n.factorial^A.card ∧
      ∀ d : ℕ, 0<d → Irreducible (H.map (raiseParameter (AlgebraicClosure ℚ) d)) := by
  let K := AlgebraicClosure ℚ
  let N := A.card*n
  have pos : 0<N := Nat.mul_pos (Finset.card_pos.mpr nonempty) (by omega)
  have sh := bank_power_shape (K:=K) hn A (by decide : 0<1)
  obtain ⟨M,bound,sep,mon,deg⟩ := exists_separable_ordering sh.1 sh.2.1 sh.2.2 pos
  let R := resolvent N M (shiftedBank n A)
  have fibre (d : ℕ) : rationalFibre K d R=resolvent N M (rationalFibre K d (shiftedBank n A)) := resolvent_map ..
  have mr : R.Monic := (first_coefficient_embedding (K:=K)).monic_map_iff.mpr (by
    change (rationalFibre K 1 R).Monic
    rw [fibre];exact mon)
  have dr : R.natDegree=N.factorial := by
    rw [←mr.natDegree_map (coefficientCover K 1)]
    change (rationalFibre K 1 R).natDegree=_
    rw [fibre,deg]
  obtain ⟨H,mh,dv,hp,le⟩ := small_joint_factor (by omega : 0<n) A mr (dr ▸ Nat.factorial_pos _)
  have geometric (d : ℕ) (hd : 0<d) :
      Irreducible (rationalFibre K d H) ∧ H.natDegree=n.factorial^A.card := by
    have shape := bank_power_shape (K:=K) hn A hd
    have atOne : (rationalFibre K 1 R).Separable := by rw [fibre];exact sep
    have atD := atOne.map (f:=(powerHom K d hd).toRingHom)
    rw [rationalFibre_power,fibre] at atD
    have divis : rationalFibre K d H∣rationalFibre K d R :=
      _root_.map_dvd (Polynomial.mapRingHom (coefficientCover K d)) dv
    rw [fibre] at divis
    have dh : (rationalFibre K d H).natDegree=H.natDegree := mh.natDegree_map _
    have rank := bank_power_rank (K:=K) hn A hd
    have key := primitive_resolvent_factor shape.1 shape.2.1 shape.2.2 atD (mh.map _) (dh ▸ hp)
      divis (dh.trans_le (le.trans rank.symm.le))
    exact ⟨key.1,dh.symm.trans (key.2.trans rank)⟩
  refine ⟨M,H,bound,mh,dv,mr,(geometric 1 (by decide)).2,?_⟩
  intro d hd
  apply ((mh.map _).irreducible_iff_irreducible_map_fraction_map (K:=RatFunc K)).mpr
  rw [Polynomial.map_map]
  exact (geometric d hd).1

#print axioms small_joint_factor
#print axioms joint_factor_certificate
end
end CunninghamChain.JonesJointFields
