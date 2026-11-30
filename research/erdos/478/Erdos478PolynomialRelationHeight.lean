import Erdos478PolynomialRelationCertificate
import Erdos478PolynomialCoordinateHouse

/-! Bit-length bounds keep the coefficient height logarithmic in the prime-divisor count. -/
namespace Erdos478.PolynomialErasures
open NumberField MultiplicativeErasures Finset
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem relation_house_bits {s B m : ℕ} (x : Fin s → K) (cap : ∀ i,house (x i)≤(2:ℝ)^m)
    (a : Fin s → ℤ) (small : ∀ i,(a i).natAbs≤B) (word : Bool) :
    house (relationValue word a x)≤(2:ℝ)^((s+2)*(B+1)*(m+1)) := by
  have mono {u v : ℕ} (h : u≤v) : (2:ℝ)^u≤2^v := pow_le_pow_right₀ (by norm_num) h
  cases word with
  | false =>
    have sumCap : ∑ i,house (x i)≤(s:ℝ)*2^m := by
      simpa using (sum_le_sum (fun i (_ : i∈univ) => cap i))
    have bR : (B:ℝ)≤2^B := by exact_mod_cast B.lt_two_pow_self.le
    have sR : (s:ℝ)≤2^s := by exact_mod_cast s.lt_two_pow_self.le
    calc
      _≤(B:ℝ)*∑ i,house (x i) := linear_house x a small
      _≤2^B*(2^s*2^m) := (mul_le_mul_of_nonneg_left sumCap (by positivity)).trans (by gcongr)
      _=2^(B+(s+m)) := by rw [pow_add,pow_add]
      _≤_ := mono (by nlinarith only [Nat.zero_le (s*B*m),Nat.zero_le (s*B),Nat.zero_le (s*m),Nat.zero_le (B*m)])
  | true =>
    have product (u : Fin s → ℕ) (hu : ∀ i,u i≤B) :
        house (∏ i,x i^(u i))≤(2:ℝ)^(m*B*s) := by
      simp only [house,map_prod,map_pow]
      calc
        _≤∏ i,‖canonicalEmbedding K (x i)^(u i)‖ := norm_prod_le _ _
        _≤∏ _i : Fin s,(2:ℝ)^(m*B) := by
          apply prod_le_prod (fun _ _ => norm_nonneg _)
          intro i _
          rw [pow_mul]
          exact (norm_pow_le _ _).trans ((pow_le_pow_left₀ (house_nonneg _) (cap i) _).trans
            (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (hu i)))
        _=_ := by simp [pow_mul]
    have pos := product (MultiplicativeErasures.posPart a) (fun i => by
      have := small i;unfold MultiplicativeErasures.posPart;omega)
    have neg := product (MultiplicativeErasures.negPart a) (fun i => by
      have := small i;unfold MultiplicativeErasures.negPart;omega)
    have sub (u v : K) : house (u-v)≤house u+house v := by simp only [house,map_sub];exact norm_sub_le _ _
    apply (sub _ _).trans
    calc
      _≤2^(m*B*s)+2^(m*B*s) := add_le_add pos neg
      _=2^(m*B*s+1) := by rw [pow_succ];ring
      _≤_ := mono (by nlinarith only [Nat.zero_le (s*B),Nat.zero_le (s*m),Nat.zero_le (B*m)])

theorem norm_relation_bits {s d : ℕ} (x : Fin s → 𝓞 K) :
    ∃ c : ℕ,0<c ∧ ∀ h B (v : Fin (d+1) → ℤ) (a : Fin s → ℤ) (word : Bool),
      (∀ j,(v j).natAbs≤2^h) → (∀ i,(a i).natAbs≤B) →
      (Algebra.norm ℤ (relationValue word a (fun i => coordinateValue v (x i)))).natAbs≤
        2^(c*(B+1)*(h+1)) := by
  obtain ⟨C,cp,height⟩ := coordinate_house_bound (d:=d) x
  let D := Module.finrank ℚ K
  let c := (s+2)*(C+1)*D
  have dp : 0<D := Module.finrank_pos
  refine ⟨c,by dsimp only [c];positivity,?_⟩
  intro h B v a word hv ha
  let z := relationValue word a (fun i => coordinateValue v (x i))
  have lim (i) : house (coordinateValue v (x i:K))≤(2:ℝ)^(C+h) := by
    rw [pow_add]
    exact (height v (2^h) hv i).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.lt_two_pow_self.le) (by positivity))
  have Z := relation_house_bits (fun i => coordinateValue v (x i:K)) lim a ha word
  have mapped : house (z:K)≤(2:ℝ)^((s+2)*(B+1)*(C+h+1)) := by
    change house (algebraMap (𝓞 K) K z)≤_
    simpa only [z,map_relationValue,map_coordinateValue] using Z
  have bound := (norm_natAbs_le_house (z:=z)).trans (pow_le_pow_left₀ (house_nonneg _) mapped D)
  have room : ((s+2)*(B+1)*(C+h+1))*D≤c*(B+1)*(h+1) := by
    dsimp [c]
    have non := Nat.zero_le ((s+2)*(B+1)*(C*h)*D)
    nlinarith only [non]
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  rw [←pow_mul] at bound
  exact bound.trans (pow_le_pow_right₀ (by norm_num) room)

#print axioms relation_house_bits
#print axioms norm_relation_bits
end
end Erdos478.PolynomialErasures
