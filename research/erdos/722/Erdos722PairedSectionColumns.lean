import Erdos722FiniteCircleColumns

/-! A nonempty row determines the eigenspace of its permitted vertical
shifts. For a single Frobenius operator that eigenspace recovers its slope. -/
namespace Erdos722.InversivePacking
open OvoidSections
variable {K : Type*} [Field K]

theorem shifts_agree (φ ψ : K →+* K) {a b c d y : K}
    (first : φ y=a*y+b) (rows : ∀ v,φ v=a*v+b ↔ ψ v=c*v+d) (h : K) :
    φ h=a*h ↔ ψ h=c*h := by
  have second := (rows y).mp first
  constructor
  · intro hh
    have hit : φ (y+h)=a*(y+h)+b := by rw [map_add,first,hh];ring
    have shifted := (rows _).mp hit
    rw [map_add] at shifted
    linear_combination shifted-second
  · intro hh
    have hit : ψ (y+h)=c*(y+h)+d := by rw [map_add,second,hh];ring
    have shifted := (rows _).mpr hit
    rw [map_add] at shifted
    linear_combination shifted-first

theorem same_row (φ : K →+* K) (eigen : ∀ t : K,t≠0 → ∃ v : K,v≠0 ∧ φ v=t*v)
    {a b c d y : K} (first : φ y=a*y+b) (rows : ∀ v,φ v=a*v+b ↔ φ v=c*v+d) :
    a=c ∧ b=d := by
  have shift := shifts_agree φ φ first rows
  have ac : a=c := by
    by_cases h : a=0
    · by_contra ne
      have cn : c≠0 := fun z ↦ ne (h.trans z.symm)
      obtain ⟨v,nv,pair⟩ := eigen c cn
      exact ne (mul_right_cancel₀ nv (((shift v).mpr pair).symm.trans pair))
    · obtain ⟨v,nv,pair⟩ := eigen a h
      exact mul_right_cancel₀ nv (pair.symm.trans ((shift v).mp pair))
  have second := (rows y).mp first
  rw [←ac] at second
  exact ⟨ac,add_left_cancel (first.symm.trans second)⟩

theorem twist_eigen (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (t : K) (nz : t≠0) :
    ∃ v : K,v≠0 ∧ θ v=t*v := by
  refine ⟨t*θ t,mul_ne_zero nz ((map_ne_zero θ).mpr nz),?_⟩
  rw [map_mul,sq]
  ring

theorem twist_ratio_injective (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (s t : Kˣ)
    (rat : (s:K)/θ (s:K)=(t:K)/θ (t:K)) : s=t := by
  have s0 : θ (s:K)≠0 := (map_ne_zero θ).mpr s.ne_zero
  have t0 : θ (t:K)≠0 := (map_ne_zero θ).mpr t.ne_zero
  have prod := (div_eq_div_iff s0 t0).mp rat
  have fixed : θ ((s:K)/t)=(s:K)/t := by
    rw [map_div₀]
    apply (div_eq_div_iff t0 t.ne_zero).mpr
    linear_combination -prod
  have id : ((s:K)/t)^2=(s:K)/t := by rw [←sq,fixed,fixed]
  have fact : ((s:K)/t)*((s:K)/t-1)=0 := by linear_combination id
  have one : (s:K)/t=1 := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (div_ne_zero s.ne_zero t.ne_zero))
  exact Units.ext ((div_eq_one_iff_eq t.ne_zero).mp one)

#print axioms shifts_agree
#print axioms same_row
#print axioms twist_eigen
#print axioms twist_ratio_injective
end Erdos722.InversivePacking
