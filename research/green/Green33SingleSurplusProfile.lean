import Green33SlideOverlapEnergy

/-! Integer counts for a finite surjection with exactly one extra label. -/
namespace Green33ThinFactor
open Finset Green33SlideConcentration
open scoped Classical BigOperators
variable {I G:Type} [Fintype I] [Fintype G] [DecidableEq G]

def counts (f:I→G) (z:G):ℕ:=(univ.filter (fun i=>f i=z)).card

theorem count_mass (f:I→G):∑ z:G,counts f z=Fintype.card I:=by
  have h:=card_eq_sum_card_fiberwise (s:=(univ:Finset I)) (t:=(univ:Finset G)) (f:=f) (fun _ _=>mem_univ _)
  simpa only [card_univ,counts] using h.symm

private theorem one_place (u:G→ℕ) (one:∑ z:G,u z=1):∃ w,∀ z,u z=if z=w then 1 else 0 := by
  have found:∃ w,0<u w:=by
    by_contra! none
    have eq:∑ z:G,u z=0:=sum_eq_zero (fun z _=>Nat.eq_zero_of_le_zero (none z))
    omega
  obtain ⟨w,pos⟩:=found
  have cut:(∑ z∈univ.erase w,u z)+u w=1:=(sum_erase_add _ _ (mem_univ w)).trans one
  have empty:(∑ z∈univ.erase w,u z)=0:=by omega
  refine ⟨w,fun z=>?_⟩
  by_cases eq:z=w
  · rw [if_pos eq,eq];omega
  rw [if_neg eq]
  have le:=single_le_sum (fun z _=>Nat.zero_le (u z)) (mem_erase.mpr ⟨eq,mem_univ z⟩)
  omega

theorem full_profile (f:I→G) (onto:Function.Surjective f)
    (size:Fintype.card I=Fintype.card G+1):∃ w,∀ z,counts f z=1+(if z=w then 1 else 0) := by
  let u z:=counts f z-1
  have eq (z:G):counts f z=1+u z:=by
    obtain ⟨i,ri⟩:=onto z
    have h:0<counts f z:=card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ri⟩⟩
    dsimp only [u];omega
  have h:=count_mass f
  simp_rw [eq] at h
  rw [sum_add_distrib] at h
  have ones:(∑ _:G,(1:ℕ))=Fintype.card G:=by simp
  rw [ones,size] at h
  obtain ⟨w,atw⟩:=one_place u (by omega)
  exact ⟨w,fun z=>by rw [eq,atw]⟩

/-- Integer weights of total mass and squared mass one form a single atom. -/
theorem integral_atom (u:G→ℤ) (mass:∑ z:G,u z=1) (square:∑ z:G,u z^2=1) :
    ∃ w,∀ z,u z=if z=w then 1 else 0 := by
  have pos (z:G):0≤u z^2-u z:=by
    rcases le_or_gt (u z) 0 with h|h
    · nlinarith only [sq_nonneg (u z),h]
    have p:1≤u z:=by omega
    nlinarith only [mul_nonneg (show 0≤u z by omega) (show 0≤u z-1 by omega)]
  have sum:(∑ z:G,(u z^2-u z))=0:=by rw [sum_sub_distrib,mass,square,sub_self]
  have binary (z:G):u z=0 ∨ u z=1:=by
    have zero: u z^2-u z=0:=(sum_eq_zero_iff_of_nonneg (fun z _=>pos z)).mp sum z (mem_univ _)
    have f:u z*(u z-1)=0:=by linarith only [zero]
    rcases mul_eq_zero.mp f with a|a
    · exact Or.inl a
    exact Or.inr (by omega)
  let b (z:G):ℕ:=(u z).toNat
  have val (z:G):(b z:ℤ)=u z:=Int.toNat_of_nonneg (by rcases binary z with h|h <;> omega)
  have nat:∑ z:G,b z=1:=by
    apply (Nat.cast_inj (R:=ℤ)).mp
    rw [Nat.cast_sum,Nat.cast_one];simp only [val,mass]
  obtain ⟨w,hit⟩:=one_place b nat
  refine ⟨w,fun z=>?_⟩
  rw [←val,hit]
  split_ifs <;> norm_num

#print axioms count_mass
#print axioms full_profile
#print axioms integral_atom
end Green33ThinFactor
