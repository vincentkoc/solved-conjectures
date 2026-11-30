import HosoyaCyclicPowerFibres

/-! Counting a power equation among roots of unity, with the affine chart's missing point. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

private def unityValue {M : ℕ} (u : rootsOfUnity M K) : K := (u.val : K)

private theorem unityValue_injective {M : ℕ} : Function.Injective (unityValue (K:=K) (M:=M)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

private def asUnity {M : ℕ} (w : K) (nw : w≠0) (hw : w^M=1) : rootsOfUnity M K :=
  ⟨Units.mk0 w nw,(mem_rootsOfUnity' ..).mpr hw⟩

theorem unity_power_count (M d : ℕ) [NeZero M] [HasEnoughRootsOfUnity K M] (c : K) :
    Nat.card {w : K // w^M=1 ∧ w^d=c} =
      if c^(M/M.gcd d)=1 then M.gcd d else 0 := by
  let G := rootsOfUnity M K
  have Mpos := Nat.pos_of_ne_zero (NeZero.ne M)
  have nonzero {w : K} (h : w^M=1) : w≠0 := by
    intro hw
    simp [hw,zero_pow Mpos.ne'] at h
  have gdiv : M.gcd d∣M := Nat.gcd_dvd_left ..
  by_cases hc : c^M=1
  · let u : G := asUnity c (nonzero hc) hc
    let equiv : {w : K // w^M=1 ∧ w^d=c} ≃ {v : G // v^d=u} :=
      { toFun := fun w => ⟨asUnity w.val (nonzero w.property.1) w.property.1,
          unityValue_injective w.property.2⟩
        invFun := fun v => ⟨unityValue v.val,(mem_rootsOfUnity' ..).mp v.val.property,
          congrArg unityValue v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext (unityValue_injective rfl) }
    rw [Nat.card_congr equiv,HosoyaCoindexFibres.power_fibre_card,HasEnoughRootsOfUnity.natCard_rootsOfUnity]
    have ord : orderOf u ∣ M := by
      exact (HasEnoughRootsOfUnity.natCard_rootsOfUnity K M) ▸ orderOf_dvd_natCard (x:=u)
    have iff : M.gcd d ∣ M/orderOf u ↔ c^(M/M.gcd d)=1 := by
      change _ ↔ unityValue (u^(M/M.gcd d))=unityValue (1:G)
      rw [unityValue_injective.eq_iff,←orderOf_dvd_iff_pow_eq_one,
        Nat.dvd_div_iff_mul_dvd ord,Nat.dvd_div_iff_mul_dvd gdiv,Nat.mul_comm]
    simp_rw [iff]
  · have miss : c^(M/M.gcd d)≠1 := by
      intro h
      apply hc
      rw [←Nat.div_mul_cancel gdiv,pow_mul,h,one_pow]
    have : IsEmpty {w : K // w^M=1 ∧ w^d=c} := ⟨by
      rintro ⟨w,hw,rfl⟩
      exact hc (by rw [←pow_mul,Nat.mul_comm,pow_mul,hw,one_pow])⟩
    simp [miss]

theorem punctured_unity_power_count (M d : ℕ) [NeZero M] [HasEnoughRootsOfUnity K M] (c : K) :
    Nat.card {w : K // (w^M=1 ∧ w^d=c) ∧ w≠1} =
      (if c^(M/M.gcd d)=1 then M.gcd d else 0) - (if c=1 then 1 else 0) := by
  classical
  let T := {w : K // w^M=1 ∧ w^d=c}
  have nz (v : T) : v.val≠0 := by
    intro h
    have := v.property.1
    simp [h,zero_pow (NeZero.ne M)] at this
  let : Finite T := Finite.of_injective (fun v : T => asUnity v.val (nz v) v.property.1)
    (fun v w h => Subtype.ext (congrArg unityValue h))
  let : Fintype T := Fintype.ofFinite T
  let Q : T → Prop := fun v => v.val=1
  let E : {w : K // (w^M=1 ∧ w^d=c) ∧ w≠1} ≃ {v : T // ¬Q v} :=
    { toFun := fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩
      invFun := fun v => ⟨v.val.val,v.val.property,v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [←unity_power_count (K:=K) M d c,Nat.card_congr E]
  change _=Nat.card T-_
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  congr 1
  split_ifs with h
  · subst c
    let base : {v : T // Q v} := ⟨⟨1,one_pow _,one_pow _⟩,rfl⟩
    have : Unique {v : T // Q v} :=
      { default := base
        uniq := fun v => Subtype.ext (Subtype.ext v.property) }
    exact Fintype.card_unique
  · have : IsEmpty {v : T // Q v} := ⟨fun v => h (by
        have e := v.val.property.2
        have hv : v.val.val=1 := v.property
        rw [hv,one_pow] at e
        exact e.symm)⟩
    exact Fintype.card_eq_zero

#print axioms unity_power_count
#print axioms punctured_unity_power_count
end
end Arxiv.«2211.10788».IndexFactorCensus
