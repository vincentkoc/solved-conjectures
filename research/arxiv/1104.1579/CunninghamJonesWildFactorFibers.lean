import CunninghamJonesBinaryReductionCount

/-! Choose a monic binary irreducible factor for each dyadic factor and count the fibers. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

abbrev binaryReduction {j : ℕ} (pos : 0<j) (i : ↥(localFactors j)) : Binary :=
  (integralFactor pos i).map PadicInt.toZMod

theorem binary_residue_exists {j : ℕ} (pos : 0<j) (i : ↥(localFactors j)) :
    ∃ g : Binary, Irreducible g ∧ g.Monic ∧ g∣binaryReduction pos i := by
  have mon := (factor_spec pos i).2.2
  have posdeg := (local_properties pos i.property).2.1.natDegree_pos
  have deg : (binaryReduction pos i).natDegree=i.val.natDegree :=
    (mon.natDegree_map _).trans (factor_spec pos i).2.1
  have nz := (mon.map PadicInt.toZMod).ne_zero
  obtain ⟨g,mem⟩ := exists_mem_normalizedFactors nz (fun unit =>
    posdeg.ne' (deg.symm.trans (natDegree_eq_zero_of_isUnit unit)))
  exact ⟨g,(Polynomial.mem_normalizedFactors_iff nz).mp mem⟩

theorem two_factor_subproduct {j : ℕ} (pos : 0<j) {a b : ↥(localFactors j)} (ab : a≠b) :
    integralFactor pos a*integralFactor pos b∣integralModel j := by
  simpa [ab] using local_subproduct pos {a,b}

theorem three_factor_subproduct {j : ℕ} (pos : 0<j) {a b c : ↥(localFactors j)}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    integralFactor pos a*integralFactor pos b*integralFactor pos c∣integralModel j := by
  simpa [ab,ac,bc,mul_assoc] using local_subproduct pos {a,b,c}

theorem one_double_fiber {α β : Type*} [Fintype α] [DecidableEq β] (f : α→β)
    (S : Finset β) (e : β) (range : ∀ a, f a∈S)
    (single : ∀ {a b}, f a=f b → f a≠e → a=b)
    (double : ∀ {a b c}, f a=e → f b=e → f c=e → a≠b → a≠c → b≠c → False) :
    Fintype.card α≤S.card+1 := by
  classical
  have card := card_eq_sum_card_fiberwise (s:=univ) (t:=S) (f:=f) (fun a _ => range a)
  have fee (g : β) : (univ.filter (fun a => f a=g)).card≤1+(if g=e then 1 else 0) := by
    by_cases eq : g=e
    · subst g
      by_contra! big
      obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := (two_lt_card_iff (s:=univ.filter (fun a => f a=e))).mp (by simpa using big)
      exact double (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 ab ac bc
    · simp only [if_neg eq,add_zero]
      by_contra! big
      obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp big
      have va := (mem_filter.mp ha).2
      have vb := (mem_filter.mp hb).2
      exact ab (single (va.trans vb.symm) (va ▸ eq))
  have h := sum_le_sum (s:=S) (fun g _ => fee g)
  rw [←card,sum_add_distrib] at h
  by_cases inside : e∈S
  · simpa [inside] using h
  · have bound : Fintype.card α≤S.card := by simpa [inside] using h
    omega

#print axioms binary_residue_exists
#print axioms one_double_fiber
end
end CunninghamChain.JonesFactorCounting
