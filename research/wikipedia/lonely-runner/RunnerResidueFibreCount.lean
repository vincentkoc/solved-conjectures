import FormalConjectures.Wikipedia.LonelyRunnerConjecture
import Mathlib.Data.Int.ModEq

/-! Count the admissible speeds in a fixed rational near-antipode certificate. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

theorem residue_count {P a L : ℕ} (hP : 0<P) (S : Finset ℕ)
    (hs : ∀ v ∈ S, v ≤ P)
    (hc : ∀ v ∈ S, ∃ z : ℤ, |z| ≤ L ∧ (a:ℤ)*v ≡ (P.gcd a:ℤ)*z [ZMOD P]) :
    S.card ≤ (P.gcd a+1)*(2*L+1) := by
  classical
  let g := P.gcd a
  let q := P/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hP
  have hqg : q*g=P := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hq : 0<q := Nat.pos_of_ne_zero (fun h => hP.ne' (by simpa [h] using hqg.symm))
  let z (v : ℕ) : ℤ := if h : v∈S then (hc v h).choose else 0
  have hz (v : ℕ) (h : v∈S) :
      |z v| ≤ L ∧ (a:ℤ)*v ≡ (g:ℤ)*z v [ZMOD P] := by
    simpa [z,h,g] using (hc v h).choose_spec
  let F (v : ℕ) := (v/q,z v)
  have card := Finset.card_le_card_of_injOn (s:=S)
    (t:=Finset.range (g+1) ×ˢ Finset.Icc (-(L:ℤ)) L) F
  have hm : Set.MapsTo F (S:Set ℕ) (Finset.range (g+1) ×ˢ Finset.Icc (-(L:ℤ)) L :
      Finset (ℕ × ℤ)) := by
    intro v hv
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr ?_,Finset.mem_Icc.mpr (abs_le.mp (hz v hv).1)⟩
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    have := hs v hv
    rw [Nat.add_mul,one_mul,Nat.mul_comm g q,hqg]
    omega
  have hi : Set.InjOn F (S:Set ℕ) := by
    intro v hv w hw eq
    have hdiv : v/q=w/q := congrArg Prod.fst eq
    have hze : z v=z w := congrArg Prod.snd eq
    have hx := (hz v hv).2
    rw [hze] at hx
    have hx' := hx.trans (hz w hw).2.symm
    have ha : a*v ≡ a*w [MOD P] := Int.natCast_modEq_iff.mp (by simpa using hx')
    have hrem : v%q=w%q := Nat.ModEq.cancel_left_div_gcd hP ha
    have h₁ := Nat.mod_add_div v q
    rw [hrem,hdiv,Nat.mod_add_div] at h₁
    exact h₁.symm
  have he : ((L:ℤ)+1 - (-(L:ℤ))).toNat=2*L+1 := by omega
  simpa only [Finset.card_product,Finset.card_range,Int.card_Icc,he] using card hm hi

#print axioms LonelyRunnerConjecture.HalfScale.residue_count

end LonelyRunnerConjecture.HalfScale
