import Green82PrimePowerCosineZeros

/-! # Counting primitive-angle zeros in the literal half-open period -/

open Polynomial Green82ReciprocalMask Green82RationalCosine Green82PrescribedOrderNecessity

namespace Green82RationalZeroCount

def zeros (A : Finset ℤ) : Set ℝ := {t | t ∈ Set.Ico 0 1 ∧ cosineSum A t=0}

theorem point_inj : Set.InjOn point (Set.Ico (0:ℝ) 1) := by
  rintro x hx y hy h
  obtain ⟨u,hu⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hp : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hxy : (x:ℂ)=y+(u:ℂ) := by
    apply mul_left_cancel₀ hp
    linear_combination hu
  have hr : x=y+(u:ℝ) := by exact_mod_cast hxy
  have h₁ : (-1:ℝ)<u := by linarith [hx.1,hy.2]
  have h₂ : (u:ℝ)<1 := by linarith [hx.2,hy.1]
  have hz : u=0 := by
    have ha : (-1:ℤ)<u := by exact_mod_cast h₁
    have hb : u<1 := by exact_mod_cast h₂
    omega
  simpa [hz] using hr

theorem finite_zeros {A : Finset ℤ} (ha : A.Nonempty) : (zeros A).Finite := by
  let D := A.sup Int.natAbs
  let P := mask D A
  have hP : P≠0 := by
    intro h
    have hv := mass D A
    change P.eval 1=_ at hv
    rw [h,eval_zero] at hv
    have := Finset.card_pos.2 ha
    omega
  have hc : P.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [ne_eq,Polynomial.map_eq_zero_iff (Int.cast_injective (α:=ℂ))]
    exact hP
  apply Set.Finite.of_injOn (f:=point) (t:={z | (P.map (Int.castRingHom ℂ)).IsRoot z})
  · intro t ht
    change (P.map (Int.castRingHom ℂ)).eval (point t)=0
    rw [eval_map]
    exact (zero_iff (fun a ha => Finset.le_sup (s:=A) (f:=Int.natAbs) ha) t).1 ht.2
  · exact point_inj.mono fun _ ht => ht.1
  · exact Polynomial.finite_setOfPred_isRoot hc

theorem totient_lower {A : Finset ℤ} (ha : A.Nonempty) {E : Finset ℕ}
    (hE : ∀ q ∈ E, 0<q) (h : Hits A E) :
    ∑ q ∈ E, q.totient ≤ (zeros A).ncard := by
  classical
  let U := E.biUnion (fun q => primitiveRoots q ℂ)
  have hcard : U.card=∑ q ∈ E, q.totient := by
    rw [Finset.card_biUnion (fun _ _ _ _ h => IsPrimitiveRoot.disjoint h)]
    simp only [Complex.card_primitiveRoots]
  have hin : (U:Set ℂ) ⊆ point '' zeros A := by
    intro z hz
    obtain ⟨q,hq,hz⟩ := Finset.mem_biUnion.1 hz
    have hp := (mem_primitiveRoots (hE q hq)).1 hz
    obtain ⟨i,hi,_,hei⟩ := (Complex.isPrimitiveRoot_iff z q (hE q hq).ne').1 hp
    obtain ⟨u,_,hu,hu0⟩ := h q hq
    have hD (a) (ha : a ∈ A) : a.natAbs ≤ A.sup Int.natAbs := Finset.le_sup ha
    have hd := (cyclotomic_iff hD u).1 hu0
    rw [hu,cyclotomic_eq_minpoly hp (hE q hq)] at hd
    have hzero := (minpoly.isIntegrallyClosed_dvd_iff (hp.isIntegral (hE q hq)) _).2 hd
    have he : point ((i:ℝ)/q)=z := by simpa [point] using hei
    refine ⟨(i:ℝ)/q,⟨⟨by positivity,(div_lt_one (by exact_mod_cast hE q hq)).2 (by exact_mod_cast hi)⟩,?_⟩,he⟩
    rw [zero_iff hD,he]
    exact hzero
  rw [← hcard,← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hin ((finite_zeros ha).image _)).trans (Set.ncard_image_le (finite_zeros ha))

#print axioms totient_lower
end Green82RationalZeroCount
