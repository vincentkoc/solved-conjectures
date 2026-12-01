import Erdos722MatchedPoleTransports
import Erdos722AffinePointCounts

/-! Parameter counts for the binary affine and field-semilinear stabilizers. -/

namespace Erdos722.FoldedSystems
open OnePoint Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def semiParameters (z : Kˣ × K × (K ≃+* K)) : {e : Equiv.Perm K // semiaffine e} :=
  ⟨z.2.2.toEquiv.trans (affinePerm z.1.val z.2.1 z.1.ne_zero),z.1.val,z.2.1,z.2.2,z.1.ne_zero,fun _ ↦ rfl⟩

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem semi_parameters_bijective : Function.Bijective (semiParameters (K:=K)) := by
  constructor
  · rintro ⟨a,b,σ⟩ ⟨a',b',τ⟩ he
    have h (x : K) : (a:K)*σ x+b=(a':K)*τ x+b' :=
      congrArg (fun z : {e : Equiv.Perm K // semiaffine e} ↦ z.val x) he
    have hb : b=b' := by simpa using h 0
    subst b'
    have ha : a=a' := Units.ext (by simpa using h 1)
    subst a'
    have eq : σ=τ := RingEquiv.ext (fun x ↦ mul_left_cancel₀ a.ne_zero (add_right_cancel (h x)))
    subst τ
    rfl
  · rintro ⟨e,a,b,σ,ha,he⟩
    exact ⟨(Units.mk0 a ha,b,σ),Subtype.ext (Equiv.ext (fun x ↦ (he x).symm))⟩

omit [DecidableEq K] in
theorem semi_parameter_count {d : ℕ} (size : Fintype.card K=2^d) :
    Nat.card {e : Equiv.Perm K // semiaffine e}=2^d*(2^d-1)*d := by
  rw [←Nat.card_congr (Equiv.ofBijective _ semi_parameters_bijective),Nat.card_prod,Nat.card_prod,
    Nat.card_units,Nat.card_eq_fintype_card,size,field_aut_count size]
  ring

omit [DecidableEq K] [CharP K 2] in
theorem additive_affine_row (L : K ≃+ K) : carriesRow L.toEquiv ∞ ∞ := by
  intro B hb
  obtain ⟨hc,hh⟩ := (mem_row _ _).mp hb
  rw [mem_row,card_map,and_iff_right hc,sum_map]
  change (∑ x∈B,L x)=0
  change (∑ x∈B,x)=0 at hh
  rw [←map_sum,hh,map_zero]

def affineParameters (z : K × (K ≃+ K)) : {e : Equiv.Perm K // carriesRow e ∞ ∞} :=
  ⟨z.2.toEquiv.trans (affinePerm 1 z.1 one_ne_zero),
    carries_trans (additive_affine_row z.2) (affine_carries 1 z.1 one_ne_zero ∞)⟩

theorem affine_parameters_bijective : Function.Bijective (affineParameters (K:=K)) := by
  constructor
  · rintro ⟨b,L⟩ ⟨b',M⟩ he
    have h (x : K) : 1*L x+b=1*M x+b' :=
      congrArg (fun z : {e : Equiv.Perm K // carriesRow e ∞ ∞} ↦ z.val x) he
    have hb : b=b' := by simpa using h 0
    subst b'
    have eq : L=M := AddEquiv.ext (fun x ↦ by simpa using h x)
    subst M
    rfl
  · rintro ⟨e,he⟩
    let g := e.trans (affinePerm 1 (-(e 0)) one_ne_zero)
    have g0 : g 0=0 := by change 1*e 0+ -(e 0)=0; simp
    have hg : carriesRow g ∞ ∞ := carries_trans he (affine_carries 1 _ one_ne_zero ∞)
    let L : K ≃+ K := { toEquiv:=g,map_add':=affine_row_add g g0 hg }
    refine ⟨(e 0,L),Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
    change 1*(1*e x+ -(e 0))+e 0=e x
    simp

theorem affine_parameter_count {d : ℕ} (size : Fintype.card K=2^d) :
    Nat.card {e : Equiv.Perm K // carriesRow e ∞ ∞}=2^d*∏ i : Fin d,(2^d-2^i.val) := by
  rw [←Nat.card_congr (Equiv.ofBijective _ affine_parameters_bijective),Nat.card_prod,
    Nat.card_eq_fintype_card,size,add_aut_count size]

#print axioms semi_parameters_bijective
#print axioms semi_parameter_count
#print axioms additive_affine_row
#print axioms affine_parameters_bijective
#print axioms affine_parameter_count
end
end Erdos722.FoldedSystems
