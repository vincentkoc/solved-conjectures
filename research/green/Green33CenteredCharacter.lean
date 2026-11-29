import Green33CoreSignedError

/-! Center a reflected core in an odd quotient before taking its character
sums. The resulting coefficients are real. -/
namespace Green33CoreSpectrum
open Finset Green33ReflectionRigidity
open scoped Pointwise ComplexConjugate
variable {G K:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

def coeff (C:Finset G) (π:G→+K) (w:K) (χ:AddChar K ℂ) : ℂ :=
  ∑ a∈C,χ (π a-w)

omit [Fintype G] [DecidableEq K] in
theorem coeff_real (C:Finset G) (c:G) (stable:reflectedPart C c=C)
    (π:G→+K) (w:K) (center:w+w=π c) (χ:AddChar K ℂ) :
    ((coeff C π w χ).re:ℂ)=coeff C π w χ := by
  apply Complex.conj_eq_iff_re.mp
  unfold coeff
  rw [map_sum]
  have mem (a:G) (ha:a∈C) : c-a∈C := (mem_filter.mp (show a∈reflectedPart C c by rwa [stable])).2
  apply sum_bij' (fun a _=>c-a) (fun a _=>c-a) mem mem
    (fun _ _=>by simp) (fun _ _=>by simp)
  intro a _
  rw [←AddChar.inv_apply_eq_conj,←χ.map_neg_eq_inv]
  congr 1
  rw [map_sub,←center]
  abel

omit [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K] in
private theorem coeff_mul (C:Finset G) (π:G→+K) (w:K) (χ:AddChar K ℂ) :
    coeff C π w χ=χ (-w)*(∑ a∈C,χ (π a)) := by
  simp only [coeff,sub_eq_add_neg,χ.map_add_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _=>mul_comm ..

omit [DecidableEq K] in
theorem centered_law (C:Finset G) (c:G) (stable:reflectedPart C c=C)
    (π:G→+K) (onto:Function.Surjective π) (w:K) (center:w+w=π c)
    (χ:AddChar K ℂ) (nz:χ≠0) :
    |(coeff C π w χ).re^2+(coeff C π w (χ+χ)).re-C.card|≤
      (C.card:ℝ)^2-2*Fintype.card G+4*(univ\(C+C)).card+4 := by
  let ψ:=χ.compAddMonoidHom π
  have non:ψ≠0 := by
    intro eq
    apply nz
    ext z
    obtain ⟨a,rfl⟩:=onto z
    exact DFunLike.congr_fun eq a
  have base:=character_law C c stable ψ non
  have mult:χ (-w)*χ (-w)*χ (π c)=1 := by
    rw [←χ.map_add_eq_mul,←χ.map_add_eq_mul,←center,show -w+-w+(w+w)=0 by abel]
    exact χ.map_zero_eq_one
  have eq:coeff C π w χ^2+coeff C π w (χ+χ)-(C.card:ℂ)=χ (-w)^2*
      ((∑ a∈C,ψ a)^2+(∑ a∈C,(ψ+ψ) a)-(C.card:ℂ)*ψ c) := by
    simp only [coeff_mul,ψ,AddChar.add_apply,AddChar.compAddMonoidHom_apply]
    linear_combination (norm:=ring) (C.card:ℂ)*mult
  have lift : (((coeff C π w χ).re^2+(coeff C π w (χ+χ)).re-C.card:ℝ):ℂ)=
      coeff C π w χ^2+coeff C π w (χ+χ)-(C.card:ℂ) := by
    push_cast
    rw [coeff_real C c stable π w center χ,coeff_real C c stable π w center (χ+χ)]
  rw [←Real.norm_eq_abs,←Complex.norm_real, lift,eq,norm_mul]
  simpa using base

#print axioms coeff_real
#print axioms centered_law
end Green33CoreSpectrum
