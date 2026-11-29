import Mathlib.Tactic

/-! Finite weighted sign patterns for the quartic Hosoya root action. -/
namespace Arxiv.«2211.10788».QuarticSigns
open Finset
open scoped Classical
noncomputable section

/-- Left multiplication by a weight-preserving element interchanges the two signs. -/
private lemma half_weight {G : Type*} [Group G] [Fintype G]
    (W : G → ℝ) (P : G → Prop) (bit : G → Bool) (want : Bool) (h : G)
    (weight : ∀ g, W (h*g)=W g) (prior : ∀ g, P (h*g) ↔ P g)
    (flip : ∀ g, bit (h*g) = !(bit g)) :
    (∑ g, if P g ∧ bit g=want then W g else 0)*2 =
      ∑ g, if P g then W g else 0 := by
  classical
  let part (b : Bool) (g : G) : ℝ := if P g ∧ bit g=b then W g else 0
  have pair (g : G) : part want g + part (!want) g = if P g then W g else 0 := by
    cases want <;> cases e : bit g <;> by_cases hg : P g <;> simp [part,e,hg]
  have swap (g : G) : part (!want) (h*g)=part want g := by
    simp only [part,prior,weight,flip]
    cases want <;> cases e : bit g <;> simp
  have equal : (∑ g, part (!want) g) = ∑ g, part want g := by
    rw [← Equiv.sum_comp (Equiv.mulLeft h) (part (!want))]
    exact sum_congr rfl (fun g _ => swap g)
  change (∑ g, part want g)*2=_
  calc
    _ = (∑ g, part want g)+(∑ g, part (!want) g) := by rw [equal]; ring
    _ = _ := by rw [←sum_add_distrib]; exact sum_congr rfl (fun g _ => pair g)

/-- Every sign pattern has equal weight when each successive coordinate can be
flipped while preserving all preceding coordinates and the weight. -/
theorem sign_pattern_sum {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (bits : G → Fin n → Bool) (W : G → ℝ)
    (flips : ∀ i : Fin n, ∃ h : G, (∀ g, W (h*g)=W g) ∧
      (∀ g j, j < i → bits (h*g) j=bits g j) ∧
      (∀ g, bits (h*g) i = !(bits g i))) (pattern : Fin n → Bool) :
    (∑ g, if bits g=pattern then W g else 0)*(2:ℝ)^n = ∑ g, W g := by
  classical
  let P (k : ℕ) (g : G) := ∀ j : Fin n, j.val < k → bits g j=pattern j
  have prefixes (k : ℕ) (hk : k ≤ n) :
      (∑ g, if P k g then W g else 0)*(2:ℝ)^k = ∑ g, W g := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      obtain ⟨h,hw,he,hb⟩ := flips i
      have stable (g : G) : P k (h*g) ↔ P k g := by
        unfold P
        exact forall_congr' fun j => forall_congr' fun hj => by rw [he g j hj]
      have step (g : G) : P (k+1) g ↔ P k g ∧ bits g i=pattern i := by
        constructor
        · intro hp
          exact ⟨fun j hj => hp j (by omega),hp i (by simp [i])⟩
        · rintro ⟨hp,hi⟩ j hj
          by_cases small : j.val < k
          · exact hp j small
          · have eq : j=i := Fin.ext (by change j.val=k; omega)
            simpa only [eq] using hi
      have half := half_weight W (P k) (fun g => bits g i) (pattern i) h hw stable hb
      simp_rw [step]
      rw [pow_succ,←mul_assoc,mul_right_comm]
      apply Eq.trans _ (ih (by omega))
      apply congrArg (fun z : ℝ => z * 2^k)
      convert! half using 1 <;> congr!
  have top (g : G) : P n g ↔ bits g=pattern := by
    exact ⟨fun h => funext fun j => h j j.isLt,fun h j _ => congrFun h j⟩
  simpa only [top] using prefixes n le_rfl

#print axioms sign_pattern_sum
end
end Arxiv.«2211.10788».QuarticSigns
