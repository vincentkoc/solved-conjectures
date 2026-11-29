import Green33FiniteProfileFeasibility

/-! Summing all ordered capacities gives the counting lower bound. With
every residue available, constant weights attain it for each positive modulus. -/
namespace Green33ForcedCycles
open Finset Green33CycleProfiles
variable {M : ℕ+} {I : Type*} [Fintype I]

theorem unit_feasible {Z : Type*} (R : Z → Finset (I×I))
    (strict : ∀ z, ∃ a b, a≠b ∧ (a,b)∈R z ∧ (b,a)∈R z) : Feasible R (fun _=>1) := by
  classical
  refine ⟨fun _=>zero_le_one,fun z=>?_⟩
  obtain ⟨a,b,ne,ab,ba⟩ := strict z
  have count : 2≤(R z).card := one_lt_card.mpr ⟨_,ab,_,ba,fun h=>ne (congrArg Prod.fst h)⟩
  simpa only [mul_one,sum_const,nsmul_eq_mul] using (show (2:ℝ) ≤ (R z).card by exact_mod_cast count)

theorem profile_mass_floor (label : I → ZMod M) (w : I → ℝ) (fit : Feasible (sumRows label) w) :
    Real.sqrt (2*(M:ℝ)) ≤ ∑ i,w i := by
  classical
  have all := sum_le_sum (s:=(univ:Finset (ZMod M))) (fun z _=>fit.2 z)
  have combine : (∑ z:ZMod M, ∑ p∈sumRows label z,w p.1*w p.2)=(∑ i,w i)^2 := by
    calc
      _ = ∑ p:I×I,w p.1*w p.2 := by
        dsimp only [sumRows]
        exact sum_fiberwise _ _ _
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,← sum_mul,pow_two]
  rw [combine,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at all
  apply (Real.sqrt_le_iff).mpr
  exact ⟨sum_nonneg (fun i _=>fit.1 i),by simpa only [mul_comm] using all⟩

theorem unrestricted_row_size (z : ZMod M) : (sumRows id z).card=M.val := by
  let e : ZMod M ↪ ZMod M×ZMod M := ⟨fun x=>(x,z-x),fun _ _ h=>congrArg Prod.fst h⟩
  have row : sumRows id z=univ.map e := by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · intro h
      have add : x+y=z := (mem_filter.mp h).2
      exact mem_map.mpr ⟨x,mem_univ _,Prod.ext rfl (by change z-x=y; rw [← add]; abel)⟩
    · intro h
      obtain ⟨a,_,eq⟩ := mem_map.mp h
      have first := congrArg Prod.fst eq
      have second := congrArg Prod.snd eq
      change a=x at first
      change z-a=y at second
      exact mem_filter.mpr ⟨mem_univ _,by change x+y=z;rw [←first,←second];abel⟩
  rw [row,card_map,card_univ,ZMod.card]

theorem unrestricted_profile_optimum (M : ℕ+) :
    ∃ w:ZMod M→ℝ, Feasible (sumRows id) w ∧ ∑ i,w i = Real.sqrt (2*(M:ℝ)) ∧
      ∀ v:ZMod M→ℝ,Feasible (sumRows id) v → ∑ i,w i ≤ ∑ i,v i := by
  let x := Real.sqrt (2/(M:ℝ))
  have mp : 0<(M:ℝ) := by exact_mod_cast M.pos
  have x2 : x*x=2/(M:ℝ) := Real.mul_self_sqrt (by positivity)
  have mx : (M:ℝ)*(x*x)=2 := by rw [x2];field_simp
  have fit : Feasible (sumRows (M:=M) id) (fun _=>x) := by
    refine ⟨fun _=>Real.sqrt_nonneg _,fun z=>?_⟩
    rw [sum_const,unrestricted_row_size,nsmul_eq_mul]
    exact mx.ge
  have value : (∑ _i:ZMod M,x)=Real.sqrt (2*(M:ℝ)) := by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,eq_comm,Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    nlinarith only [congrArg (fun u:ℝ=>(M:ℝ)*u) mx]
  exact ⟨fun _=>x,fit,value,fun v h=>value.le.trans (profile_mass_floor id v h)⟩

#print axioms unit_feasible
#print axioms profile_mass_floor
#print axioms unrestricted_row_size
#print axioms unrestricted_profile_optimum
end Green33ForcedCycles
