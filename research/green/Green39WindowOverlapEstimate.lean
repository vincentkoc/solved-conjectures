import Green39MarkedWindowLaw

/-! # A uniform bound in terms of overlap and the number of conflicting anchors -/

open Finset Real Green39GapConditioning Green39GapInfluences Green39MarkedWindowLaw
open Green39IndependentHitting Green39WeightedSubsetAverage
open scoped Classical

namespace Green39WindowOverlapEstimate

variable {X I : Type*} [Fintype X] [DecidableEq X] [DecidableEq I]

private theorem exceptional_sum (V U : Finset I) (t : ℝ) (pos : 0≤t) :
    (∑ j∈V,if j∈U then t else 0) ≤ U.card*t := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ pos
  exact_mod_cast card_le_card (show V.filter (·∈U) ⊆ U from fun j hj => (mem_filter.mp hj).2)

theorem row (S : Finset I) (site : I → X) (B : I → Finset X) (i : I) (hi : i∈S)
    (m H : ℕ) (size : ∀ j∈S,(B j).card=m) (away : ∀ j∈S,site j∉B j)
    (fit : ∀ j∈S,j≠i → site i∉B j → site j∉B i → ((B j)∩(B i)).card≤H)
    (twins clashes : Finset I)
    (twin : ∀ j∈S,site j=site i → j∈twins)
    (clash : ∀ j∈S,site i∈B j ∨ site j∈B i → j∈clashes)
    {p q : ℝ} (norm : p+q=1) (pp : 0≤p) (qq : 0≤q) :
    let h := p*q^m
    let e := q^(m-H)
    (∑ j∈S.erase i,changeProb p q (site i) (B i) (site j) (B j)) ≤
      S.card*(p*e-h)+twins.card*e+clashes.card*h := by
  intro h e
  have qo : q≤1 := by linarith
  have hn : 0≤h := by dsimp [h]; positivity
  have en : 0≤e := pow_nonneg qq _
  have dn : 0≤p*e-h := sub_nonneg.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one qq qo (Nat.sub_le ..)) pp)
  have term (j) (hj : j∈S.erase i) : changeProb p q (site i) (B i) (site j) (B j) ≤
      (p*e-h)+(if j∈twins then e else 0)+(if j∈clashes then h else 0) := by
    obtain ⟨ji,js⟩ := mem_erase.mp hj
    have tpos : 0≤(if j∈twins then e else 0) := by split <;> positivity
    have cpos : 0≤(if j∈clashes then h else 0) := by split <;> positivity
    by_cases cross : site i∈B j ∨ site j∈B i
    · have different : site j≠site i := by
        rintro eq
        rcases cross with c|c
        · exact away j js (eq ▸ c)
        · exact away i hi (eq ▸ c)
      rw [Green39GapInfluences.clash norm different cross (away j js),size j js,if_pos (clash j js cross)]
      change h≤_
      linarith only [dn,tpos]
    push Not at cross
    have count := card_sdiff_add_card_inter (B j) (B i)
    rw [size j js] at count
    have ov := fit j js ji cross.1 cross.2
    have ub : q^((B j)\(B i)).card≤e := pow_le_pow_of_le_one qq qo (by omega)
    by_cases equal : site j=site i
    · have t := coincident (B:=B i) norm (away j js)
      rw [←equal, t, size j js,if_pos (twin j js equal)]
      change _-h ≤ _
      linarith only [ub,hn,dn,cpos]
    · rw [distinct norm equal cross.1 cross.2 (away j js),size j js]
      change p*_-h≤_
      linarith only [mul_le_mul_of_nonneg_left ub pp,tpos,cpos]
  have x := sum_le_sum term
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at x
  have small : (((S.erase i).card:ℕ):ℝ)≤S.card := by exact_mod_cast card_le_card (erase_subset i S)
  exact x.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right small dn)
    (exceptional_sum _ _ _ en)) (exceptional_sum _ _ _ hn))

#print axioms row

end Green39WindowOverlapEstimate
