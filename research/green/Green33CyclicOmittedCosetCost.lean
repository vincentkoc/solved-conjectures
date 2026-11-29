import Green33UniformSupportGap

/-! Bounds for the literal ordinary cyclic-basis hypothesis on all multiples
of the quotient order. The one-hole leading coefficient has an explicit gap
above the Green counting constant after normalization by the ambient order. -/
namespace Green33SupportProfile
open Finset Green33ForcedCycles Green33ForcedLift
open scoped Classical Pointwise

theorem omitted_cyclic_cost (M P : ℕ+) (order : 3≤M.val) (A : Finset (ZMod (M*P)))
    (full : A+A=univ) (a : ZMod M) (missing : ∀ x∈A,reduction M P x≠a) :
    Real.sqrt (2*((M:ℝ)-1)^2/((M:ℝ)-2))*Real.sqrt P≤(A.card:ℝ)+((M:ℝ)-1)/2 := by
  let S:Finset (ZMod M):=univ.erase a
  have size:S.card=M.val-1 := by simp [S,card_erase_of_mem (mem_univ a),ZMod.card]
  have cast:(S.card:ℝ)=(M:ℝ)-1 := by rw [size,Nat.cast_sub (show 1≤M.val by omega),Nat.cast_one]
  have onS (x) (hx:x∈A) : reduction M P x∈S := mem_erase.mpr ⟨missing x hx,mem_univ _⟩
  have bound:=supported_basis_size (reduction M P) A full S (by omega) onS P.val P.property (cyclic_fiber_lower M P)
  rw [cast] at bound
  have num:2*((M:ℝ)-1)*((M:ℝ)-1)=2*((M:ℝ)-1)^2 := by ring
  have den:(M:ℝ)-1-1=(M:ℝ)-2 := by ring
  simpa only [num,den] using bound

theorem normalized_omission_cost (M : ℕ+) (order : 3≤M.val) :
    2*((M:ℝ)-1)^2/(((M:ℝ)-2)*M)=2+2/(((M:ℝ)-2)*M) ∧
     2<2*((M:ℝ)-1)^2/(((M:ℝ)-2)*M) := by
  have m:(3:ℝ)≤M := by exact_mod_cast order
  have pos:0<((M:ℝ)-2)*M := by exact mul_pos (by linarith) (by linarith)
  have eq:2*((M:ℝ)-1)^2/(((M:ℝ)-2)*M)=2+2/(((M:ℝ)-2)*M) := by
    apply (div_eq_iff pos.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ pos.ne']
    ring
  exact ⟨eq,by rw [eq]; exact lt_add_of_pos_right _ (div_pos (by norm_num) pos)⟩

theorem cyclic_supported_gap (M : ℕ+) (S : Finset (ZMod M)) (two : 2≤S.card)
    (missing : S.card<M.val-1) :
    ∃ c:ℝ,Real.sqrt (2*S.card*((M:ℝ)-1)/(S.card-1:ℝ))<c ∧
      ∀ (P : ℕ+) (A : Finset (ZMod (M*P))), A+A=univ → (∀ x∈A,reduction M P x∈S) →
        c*Real.sqrt P≤(A.card:ℝ)+S.card/2 := by
  obtain ⟨c,gap,all⟩:=cyclic_basis_gap S two missing
  exact ⟨c,gap,fun P A full supp=>all (reduction M P) A full supp P.val P.property (cyclic_fiber_lower M P)⟩

#print axioms omitted_cyclic_cost
#print axioms normalized_omission_cost
#print axioms cyclic_supported_gap
end Green33SupportProfile
