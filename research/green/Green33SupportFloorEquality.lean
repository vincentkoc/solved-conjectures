import Green33ProperSupportFloor

/-! Equality in the distinct-label mass bound puts all positive excess
of the convolution on a single residue. -/
namespace Green33SupportProfile
open Finset Green33SlideConcentration
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem equality_spectrum (w : G→ℝ) (t : ℝ) (floor : ∀ z,t≤row w z)
    (tight : ((Fintype.card G:ℝ)-1)*t+(∑ x,w x^2)=(∑ x,w x)^2)
    (χ : AddChar G ℂ) (ne : χ≠0) :
    ‖transform (fun x=>(w x:ℂ)) χ‖^2 = ∑ z,surplus w t z := by
  let E := (∑ x,w x)^2-(Fintype.card G:ℝ)*t
  let X := (univ:Finset (AddChar G ℂ)).erase 0
  have bound (ψ) (h : ψ∈X) : ‖transform (fun x=>(w x:ℂ)) ψ‖^2≤E :=
    row_spectral_bound w t floor ψ (mem_erase.mp h).1
  have same : (∑ ψ∈X,‖transform (fun x=>(w x:ℂ)) ψ‖^2)=∑ _ψ∈X,E := by
    have energy:=nontrivial_energy w
    change (∑ ψ∈X,‖transform (fun x=>(w x:ℂ)) ψ‖^2)+_= _ at energy
    rw [sum_const,nsmul_eq_mul,show (X.card:ℝ)=(Fintype.card G:ℝ)-1 from nontrivial_count]
    dsimp only [E]
    nlinarith only [energy,congrArg (fun v:ℝ=>(Fintype.card G:ℝ)*v) tight]
  rw [surplus_mass]
  exact ((sum_eq_sum_iff_of_le bound).mp same) χ (mem_erase.mpr ⟨ne,mem_univ _⟩)

theorem surplus_square (w : G→ℝ) (t : ℝ) (floor : ∀ z,t≤row w z)
    (tight : ((Fintype.card G:ℝ)-1)*t+(∑ x,w x^2)=(∑ x,w x)^2) :
    (∑ z,surplus w t z)^2=∑ z,surplus w t z^2 := by
  let E:=∑ z,surplus w t z
  have ep : 0≤E := sum_nonneg (fun x _=>sub_nonneg.mpr (floor x))
  have magnitude (χ:AddChar G ℂ) : ‖transform (fun x=>(surplus w t x:ℂ)) χ‖=E := by
    by_cases ne:χ=0
    · subst χ
      simp only [transform,AddChar.zero_apply,mul_one,←Complex.ofReal_sum,Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_of_nonneg ep
    · rw [surplus_transform w t χ ne,norm_pow,equality_spectrum w t floor tight χ ne]
  have h:=parseval (fun x=>(surplus w t x:ℂ))
  simp only [magnitude,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h

omit [AddCommGroup G] in
theorem nonnegative_atom [Nonempty G] (u:G→ℝ) (pos:∀ x,0≤u x) (square:(∑ x,u x)^2=∑ x,u x^2) :
    ∃ a,∀ x,x≠a → u x=0 := by
  classical
  by_cases some : ∃ a,0<u a
  · obtain ⟨a,ap⟩:=some
    let v:=∑ x,u x
    have below (x:G) : u x≤v := single_le_sum (fun y _=>pos y) (mem_univ x)
    have sum : ∑ x,u x*(v-u x)=0 := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,←sq]
      dsimp only [v]
      linarith only [square]
    have each:= (sum_eq_zero_iff_of_nonneg (fun x _=>mul_nonneg (pos x) (sub_nonneg.mpr (below x)))).mp sum a (mem_univ a)
    have va : u a=v := by rcases mul_eq_zero.mp each with h|h <;> linarith
    have rest : ∑ x∈(univ:Finset G).erase a,u x=0 := by
      have h:=sum_erase_add (univ:Finset G) u (mem_univ a)
      dsimp only [v] at va
      linarith
    exact ⟨a,fun x ne=>(sum_eq_zero_iff_of_nonneg (fun y _=>pos y)).mp rest x (mem_erase.mpr ⟨ne,mem_univ _⟩)⟩
  · push Not at some
    exact ⟨Classical.arbitrary G,fun x _=>le_antisymm (some x) (pos x)⟩

theorem single_surplus (w : G→ℝ) (t : ℝ) (floor : ∀ z,t≤row w z)
    (tight : ((Fintype.card G:ℝ)-1)*t+(∑ x,w x^2)=(∑ x,w x)^2) :
    ∃ a,∀ x,x≠a → row w x=t := by
  obtain ⟨a,hit⟩:=nonnegative_atom (surplus w t) (fun x=>sub_nonneg.mpr (floor x)) (surplus_square w t floor tight)
  exact ⟨a,fun x ne=>sub_eq_zero.mp (hit x ne)⟩

#print axioms equality_spectrum
#print axioms surplus_square
#print axioms nonnegative_atom
#print axioms single_surplus
end Green33SupportProfile
