import Green51BlockBinomialBounds
import Green51FrameTransversalCounts

/-! # A uniform comparison of allowed transversal profiles with one-direction incidence -/

open scoped Pointwise

namespace Green51RootScarcity
open Green51ExceptionalRoots Green51DirectionCounts Finset
open scoped Pointwise Classical

theorem profile_budget {m k c d : ℕ} (large : 4≤ c) (five : c≠5) (prod : c*d=k) (valid : k≤4*m) :
    m.choose d*8^d ≤ (4*m).choose k*2^(3*k/4) := by
  rw [show (8:ℕ)=2^3 by decide,←pow_mul]
  have d4 := (Nat.mul_le_mul_right d large).trans_eq prod
  by_cases eq : c=4
  · have kk : k=4*d := eq ▸ prod.symm
    rw [kk,show 3*(4*d)/4=3*d by omega]
    exact Nat.mul_le_mul_right _ (choose_scale 4 m d (by decide))
  · have d6 := (Nat.mul_le_mul_right d (show 6≤ c by omega)).trans_eq prod
    by_cases low : k≤2*m
    · have a := (Nat.choose_le_choose d (by omega : m≤4*m)).trans
          (half_monotone (by omega : d≤ k) (by omega : k≤(4*m)/2))
      exact Nat.mul_le_mul a (Nat.pow_le_pow_right (by decide) (by omega))
    · have a : 2^(4*m-k)≤(4*m).choose k := by
        rw [←Nat.choose_symm valid]; exact paired_choices _ _ (by omega)
      calc
        _ ≤ 2^m*2^(3*d) := Nat.mul_le_mul_right _ (Nat.choose_le_two_pow m d)
        _ = 2^(m+3*d) := (pow_add ..).symm
        _ ≤ 2^((4*m-k)+(3*k/4)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = _*_ := pow_add ..
        _ ≤ _ := Nat.mul_le_mul_right _ a

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def eligibleRows (g : V×V×V) (k : ℕ) : Finset (Finset V) :=
  if Function.Injective (space g.1 g.2.1 g.2.2) then
    ((range (k+1)).filter (fun d => ∃ c : ℕ, 4≤ c ∧ c≠5 ∧ c*d=k)).biUnion (transversals g)
  else ∅

theorem eligibleRows_card {m k : ℕ} (ord : Fintype.card V=8*m) (valid : k≤4*m) (g : V×V×V) :
    (eligibleRows g k).card≤(k+1)*((4*m).choose k*2^(3*k/4)) := by
  by_cases inj : Function.Injective (space g.1 g.2.1 g.2.2)
  · rw [eligibleRows,if_pos inj]
    let S := (range (k+1)).filter (fun d => ∃ c : ℕ, 4≤ c ∧ c≠5 ∧ c*d=k)
    have each (d : ℕ) (hd : d∈S) : (transversals g d).card≤(4*m).choose k*2^(3*k/4) := by
      obtain ⟨_,c,hc,ne,prod⟩ := mem_filter.mp hd
      rw [transversal_count ord g inj]
      exact profile_budget hc ne prod valid
    have size : S.card≤ k+1 := (card_filter_le ..).trans_eq (card_range _)
    exact (card_biUnion_le (s:=S) (t:=transversals g)).trans ((sum_le_sum each).trans
      (by simpa using Nat.mul_le_mul_right ((4*m).choose k*2^(3*k/4)) size))
  · simp [eligibleRows,inj]

theorem mem_eligibleRows {g : V×V×V} {k c : ℕ} {D : Finset V}
    (inj : Function.Injective (space g.1 g.2.1 g.2.2))
    (avoid : ∀ x : {s : ZMod 2×ZMod 2×ZMod 2 // s≠0}, space g.1 g.2.1 g.2.2 x.val∉D+D)
    (big : 4≤ c) (ne : c≠5) (prod : c*D.card=k) : D∈eligibleRows g k := by
  have le := (Nat.mul_le_mul_right D.card (show 1≤ c by omega)).trans_eq prod
  rw [eligibleRows,if_pos inj]
  exact mem_biUnion.mpr ⟨D.card,mem_filter.mpr ⟨mem_range.mpr (by omega),c,big,ne,prod⟩,
    mem_filter.mpr ⟨mem_univ _,avoid,rfl⟩⟩

end Green51RootScarcity

#print axioms Green51RootScarcity.profile_budget
#print axioms Green51RootScarcity.eligibleRows
#print axioms Green51RootScarcity.eligibleRows_card
#print axioms Green51RootScarcity.mem_eligibleRows
