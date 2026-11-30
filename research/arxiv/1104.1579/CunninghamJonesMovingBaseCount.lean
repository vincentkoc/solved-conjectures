import CunninghamJonesMovingCoefficient
import CunninghamJonesParameterMass
import CunninghamJonesFirstParameter

/-! Exception counts uniform over all prime-power degrees and a growing interval
of Jones parameters. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Polynomial JonesParameterGap
open scoped Classical
noncomputable section

def parameters (T : ℕ) := (range (T+1)).filter fun t => 3 ≤ t ∧ Odd t

def badBases (T X : ℕ) := X.primesLE.filter fun q => ∃ t ∈ parameters T, ∃ n : ℕ,
  ¬Irreducible ((jonesSumPolynomial (jonesConstant t) (q^n)).map (Int.castRingHom ℚ))

private theorem six_base {q n : ℕ} (pr : q.Prime) (red :
    ¬Irreducible ((jonesSumPolynomial 6 (q^n)).map (Int.castRingHom ℚ))) : q=3 := by
  rcases n with _|n
  · exfalso
    apply red
    rw [pow_zero]
    apply Polynomial.irreducible_of_degree_eq_one
    apply (Polynomial.degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1)).mpr
    rw [((jonesSumPolynomial_shape 6 1).2 (by decide)).natDegree_map]
    exact (jonesSumPolynomial_shape 6 1).1
  · have bound : 2 ≤ q^(n+1) := pr.two_le.trans (Nat.le_self_pow (by omega) _)
    have eq := not_not.mp (fun no => red ((jones_first_parameter_irreducible_iff _ bound).mpr no))
    have dvd : q ∣ 3 := eq ▸ dvd_pow_self q (Nat.succ_ne_zero n)
    exact (Nat.prime_dvd_prime_iff_eq pr (by decide)).mp dvd

theorem base_cover (T X R H : ℕ) (cut : X ≤ (R+1)^2*H) :
    badBases T X ⊆ {3} ∪ (parameters T).biUnion (fun t => ramified (jonesConstant t)) ∪
      (active T).biUnion (fun t => budgets (jonesConstant t) R H) := by
  intro q h
  obtain ⟨qx,t,pt,n,red⟩ := mem_filter.mp h
  have pr := Nat.prime_of_mem_primesLE qx
  let _ : Fact q.Prime := ⟨pr⟩
  obtain ⟨lo,odd⟩ := (mem_filter.mp pt).2
  obtain ⟨six,size,mod⟩ := parameter_size lo odd
  let m := jonesConstant t
  by_cases eq : m=6
  · change ¬Irreducible ((jonesSumPolynomial m (q^n)).map (Int.castRingHom ℚ)) at red
    rw [eq] at red
    exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr (six_base pr red)))
  by_cases ram : q ∈ ramified m
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨t,pt,ram⟩))
  have regular : ¬q∣m := fun dv => ram (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by dsimp [m];omega⟩))
  have pos : 0 < m := by dsimp [m];omega
  have tot : ¬q∣m.totient := fun dv => ram (mem_union_right _ (Nat.mem_primeFactors.mpr
    ⟨pr,dv,(Nat.totient_pos.mpr pos).ne'⟩))
  have ex : t ∈ active T := mem_filter.mpr ⟨(mem_filter.mp pt).1,lo,odd,q^n,pow_pos pr.pos _,
    (pr.coprime_iff_not_dvd.mpr tot).pow_left _,red⟩
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨t,ex,?_⟩
  by_contra no
  apply red
  exact irreducible_at_base (m:=m) (by dsimp [m] at *;omega) mod regular tot no
    ((Nat.mem_primesLE.mp qx).1.trans cut) n

theorem uniform_count (T X R H : ℕ) (cut : X ≤ (R+1)^2*H) :
    (badBases T X).card ≤ 1+(T+1)*(4*T)+4*T*(H^2+4*(R+1)^2*R) := by
  let w := H^2+4*(R+1)^2*R
  have rm : ((parameters T).biUnion fun t => ramified (jonesConstant t)).card ≤ (T+1)*(4*T) := by
    apply (card_biUnion_le ..).trans
    calc
      _ ≤ ∑ _t∈parameters T, 4*T := by
        apply sum_le_sum
        intro t ht
        obtain ⟨rt,lo,odd⟩ := mem_filter.mp ht
        obtain ⟨six,size,_⟩ := parameter_size lo odd
        exact (ramified_card (by omega) size).trans (Nat.mul_le_mul_left 4 (Nat.lt_succ_iff.mp (mem_range.mp rt)))
      _ = (parameters T).card*(4*T) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _))
  have bu : ((active T).biUnion fun t => budgets (jonesConstant t) R H).card ≤ 4*T*w := by
    apply (card_biUnion_le ..).trans
    calc
      _ ≤ ∑ t∈active T, t*(2*w) := by
        apply sum_le_sum
        intro t ht
        have ex := (mem_filter.mp ht).2
        obtain ⟨six,size,_⟩ := parameter_size ex.1 ex.2.1
        exact (budgets_card (by omega) size R H).trans_eq (by dsimp [w];ring)
      _ ≤ _ := by
        rw [←sum_mul]
        calc
          _ ≤ (2*T)*(2*w) := Nat.mul_le_mul_right _ (parameter_mass T)
          _ = _ := by ring
  have outer := (card_le_card (base_cover T X R H cut)).trans (card_union_le ..)
  have inner := outer.trans (Nat.add_le_add_right (card_union_le ..) _)
  simp only [card_singleton] at inner
  exact inner.trans (Nat.add_le_add (Nat.add_le_add_left rm 1) bu)

#print axioms base_cover
#print axioms uniform_count
end
end CunninghamChain.JonesOrderGrid
