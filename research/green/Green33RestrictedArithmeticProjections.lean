import Green33ProjectionGraphPaths

/-! Katz and Tao's restricted sum–difference estimate, with the three size
parameters retained. See Theorem 1.1 and Section 3 of arXiv:math/9906097. -/

namespace Green33Projection

noncomputable section
open scoped Classical
open Finset

variable {G : Type*} [AddCommGroup G] {A B C : Finset G}

abbrev Edges (r : A → B → Prop) := Σ a : A, Neighbor r a

omit [AddCommGroup G] in
private theorem fan_count (r : A → B → Prop) :
    Fintype.card (Edges r) ^ 2 ≤ A.card * Fintype.card (Fan r) := by
  let d (a : A) := Fintype.card (Neighbor r a)
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset A)
    (fun _ _ => Nat.zero_le 1) (fun i _ => Nat.zero_le (d i ^ 2))
    (r := d) (fun i _ => by simp)
  simpa [Edges, Fan, Fintype.card_sigma, Fintype.card_prod, d, sq] using h

private theorem sizes {p v a b c t : ℕ} (fan : p^2 ≤ a*v)
    (chain : v^4 ≤ t*(c*c)*(b*b)*(c*b)) (inj : t ≤ v*(a*b)) :
    p^6 ≤ a^4*b^4*c^3 := by
  have v4 : v^4 ≤ v*(a*b^4*c^3) := calc
    _ ≤ _ := chain
    _ ≤ v*(a*b)*(c*c)*(b*b)*(c*b) := by gcongr
    _ = _ := by ring
  by_cases zero : v = 0
  · rw [zero,mul_zero] at fan
    have : p = 0 := by simpa using fan
    simp [this]
  have v3 : v^3 ≤ a*b^4*c^3 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero zero)
    simpa only [← pow_succ'] using v4
  calc
    _ = (p^2)^3 := by ring
    _ ≤ (a*v)^3 := Nat.pow_le_pow_left fan _
    _ = a^3*v^3 := mul_pow _ _ _
    _ ≤ a^3*(a*b^4*c^3) := Nat.mul_le_mul_left _ v3
    _ = _ := by ring

private theorem replace_factors {v t a b c y z : ℕ}
    (bound : v^4 ≤ t*a*b*c) (ha : a=z*z) (hb : b=y*y) (hc : c=z*y) :
    v^4 ≤ t*(z*z)*(y*y)*(z*y) := by simpa only [ha,hb,hc] using bound

private theorem projection_count {V X Y Z : Type*}
    [Fintype V] [Fintype X] [Fintype Y] [Fintype Z]
    (f : V → Z × Z) (g : V → Y × Y) (h : V → Z × Y)
    (code : Chain f g h → V × X × Y) (inj : Function.Injective code)
    (p : ℕ) (fan : p^2 ≤ Nat.card X * Nat.card V) :
    p^6 ≤ Nat.card X ^ 4 * Nat.card Y ^ 4 * Nat.card Z ^ 3 := by
  apply sizes (t := Nat.card (Chain f g h)) fan
  · exact replace_factors (nat_chain_count f g h) (Nat.card_prod Z Z)
      (Nat.card_prod Y Y) (Nat.card_prod Z Y)
  · exact (Nat.card_le_card_of_injective code inj).trans_eq ((Nat.card_prod V (X × Y)).trans
      (congrArg (Nat.card V * ·) (Nat.card_prod X Y)))

theorem separated_projection (r : A → B → Prop)
    (sums : ∀ a b, r a b → (a : G) + b ∈ C)
    (sep : ∀ a b a' b', r a b → r a' b' → (a : G) - b = (a' : G) - b' → a = a' ∧ b = b') :
    Nat.card (Edges r) ^ 6 ≤ A.card ^ 4 * B.card ^ 4 * C.card ^ 3 := by
  have hsizes : Nat.card (Edges r)^2 ≤ Nat.card A * Nat.card (Fan r) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using fan_count r
  have count := projection_count _ _ _ (Fan.code sums) (Fan.code_injective sums sep) _ hsizes
  have hA : Nat.card A = A.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hB : Nat.card B = B.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hC : Nat.card C = C.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simpa only [hA,hB,hC] using count

/-- If representatives of the differences in D can be chosen in A × B with
sums in C, then |D|⁶ ≤ |A|⁴ |B|⁴ |C|³. -/
theorem restricted_differences (D : Finset G)
    (cover : ∀ d ∈ D, ∃ a ∈ A, ∃ b ∈ B, a - b = d ∧ a + b ∈ C) :
    D.card ^ 6 ≤ A.card ^ 4 * B.card ^ 4 * C.card ^ 3 := by
  have pick (d : D) : ∃ a : A, ∃ b : B, (a : G) - b = d ∧ (a : G) + b ∈ C := by
    obtain ⟨a,ha,b,hb,h,s⟩ := cover d d.property
    exact ⟨⟨a,ha⟩, ⟨b,hb⟩, h,s⟩
  choose a b hab hs using pick
  let rel (x : A) (y : B) : Prop := ∃ d : D, x = a d ∧ y = b d
  have sep : ∀ x y x' y', rel x y → rel x' y' → (x : G) - y = (x' : G) - y' →
      x = x' ∧ y = y' := by
    rintro _ _ _ _ ⟨d,rfl,rfl⟩ ⟨d',rfl,rfl⟩ eq
    rw [hab,hab] at eq
    have : d = d' := Subtype.ext eq
    subst d'
    exact ⟨rfl,rfl⟩
  have hsums : ∀ x y, rel x y → (x : G) + y ∈ C := by
    rintro x y ⟨d,rfl,rfl⟩
    exact hs d
  have main := separated_projection rel hsums sep
  let edge (d : D) : Edges rel := ⟨a d, ⟨b d, d, rfl, rfl⟩⟩
  have inject : Function.Injective edge := by
    intro d d' he
    have proj := congrArg (fun e : Edges rel => (e.1 : G) - (e.2.val : G)) he
    change (a d : G) - b d = (a d' : G) - b d' at proj
    exact Subtype.ext ((hab d).symm.trans (proj.trans (hab d')))
  have count := Nat.card_le_card_of_injective edge inject
  have hD : Nat.card D = D.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (Nat.pow_le_pow_left (hD.symm.le.trans count) 6).trans main

#print axioms separated_projection
#print axioms restricted_differences

end
end Green33Projection
