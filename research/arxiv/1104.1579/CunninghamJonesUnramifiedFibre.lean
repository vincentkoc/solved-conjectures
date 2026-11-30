import CunninghamJonesParameterCompletion

/-! All simple geometric sheets at a regular value lift into the same power series ring. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem local_splits_of_regular {p : K[X]} (hm : p.Monic) (hd : 0 < p.natDegree)
    {b : K} (sep : (p-C b).Separable) : (localFibre p b).Splits := by
  classical
  let f := p-C b
  let q := localFibre p b
  have df : f.natDegree=p.natDegree := natDegree_sub_C
  have nz : f≠0 := fun h => by rw [h,natDegree_zero] at df; omega
  have dq : q.natDegree=p.natDegree :=
    natDegree_sub_C.trans (hm.natDegree_map _)
  have qnz := (localFibre_monic hm hd b).ne_zero
  let S := f.roots.toFinset
  have sz : S.card=p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup ((nodup_roots_iff_of_splits nz (IsAlgClosed.splits f)).mpr sep),
      ←(IsAlgClosed.splits f).natDegree_eq_card_roots,df]
  have lift (x : S) : ∃ z : PowerSeries K, q.IsRoot z ∧ PowerSeries.constantCoeff z=x := by
    have hx := (mem_roots nz).mp (Multiset.mem_toFinset.mp x.2)
    have dr := sep.eval₂_derivative_ne_zero (RingHom.id K) (x:=x.val) hx
    apply simple_lift hm hd
    · exact sub_eq_zero.mp (by simpa [f,IsRoot] using hx)
    · change (p-C b).derivative.eval x.val ≠ 0 at dr
      simpa using dr
  let j (x : S) : q.roots.toFinset := ⟨(lift x).choose,
    Multiset.mem_toFinset.mpr ((mem_roots qnz).mpr (lift x).choose_spec.1)⟩
  have inj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    rw [←(lift x).choose_spec.2,←(lift y).choose_spec.2]
    exact congrArg PowerSeries.constantCoeff (congrArg Subtype.val h)
  apply splits_iff_card_roots.mpr
  exact le_antisymm (Polynomial.card_roots' _) (dq ▸ sz ▸
    (Finset.card_le_card_of_injective inj).trans (Multiset.toFinset_card_le _))

theorem regular_splitting_embedding {p : K[X]} (hm : p.Monic) (hd : 0 < p.natDegree)
    {b : K} (sep : (p-C b).Separable) :
    ∃ j : (genericFibre p).SplittingField →+* seriesField K,
      j.comp (algebraMap (baseField p) (genericFibre p).SplittingField)=branchHom p hd b := by
  let : Algebra (baseField p) (seriesField K) := (branchHom p hd b).toAlgebra
  have sp : ((genericFibre p).map (algebraMap (baseField p) (seriesField K))).Splits := by
    rw [show algebraMap (baseField p) (seriesField K)=branchHom p hd b from rfl,
      branchHom_genericFibre]
    exact (local_splits_of_regular hm hd sep).map _
  let j := SplittingField.lift (genericFibre p) sp
  exact ⟨j.toRingHom,RingHom.ext j.commutes⟩

#print axioms local_splits_of_regular
#print axioms regular_splitting_embedding
end
end CunninghamChain.JonesMonodromy
