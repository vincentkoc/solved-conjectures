import TaxicabQuinticSperner

/-! The common part of several quintic cofactors is large in terms of the original value. -/
namespace Taxicab.FifthPowerFactors
open Finset

theorem common_magnitude {x : ℕ} {S : Finset (ℕ × ℕ)} (nonempty : S.Nonempty)
    (valid : ∀ z∈S, z∈reps x) :
    x^5 ≤ (ramifier x * S.gcd key)^5 * (16*x)^S.card := by
  classical
  let P := ∏ z ∈ S,span z
  let G := S.gcd key
  obtain ⟨w,hw⟩ := nonempty
  obtain ⟨wp,_,wv⟩ := mem_reps.mp (valid w hw)
  have xp : 0<x := by rw [← wv]; positivity
  have rp : 0<ramifier x := by unfold ramifier; split <;> decide
  have copos (z : ℕ × ℕ) (h : z∈S) : 0<key z := by
    obtain ⟨pos,_,v⟩ := mem_reps.mp (valid z h)
    by_contra! no
    have eq : key z=0 := by omega
    have r := restore_part z.1 z.2
    change key z * _ = _ at r
    rw [eq,zero_mul] at r
    have f := product_cofactor z.1 z.2
    rw [← r,mul_zero,v] at f
    omega
  have gp : 0<G := by
    by_contra! hz
    have d : G ∣ key w := gcd_dvd hw
    rw [show G=0 by omega,zero_dvd_iff] at d
    exact (copos w hw).ne' d
  have pp : 0<P := prod_pos fun z hz => by
    have h := (mem_reps.mp (valid z hz)).1
    dsimp [span]; omega
  have dd : x/ramifier x ∣ G*P := by
    change _ ∣ S.gcd key * P
    rw [← show normalize P = P by simp,← Finset.gcd_mul_right]
    apply Finset.dvd_gcd
    intro z hz
    have v := (mem_reps.mp (valid z hz)).2.2
    have row := part_times_sum z.1 z.2
    rw [v] at row
    change key z * span z = _ at row
    rw [← row]
    simpa only [normalize_eq] using mul_dvd_mul_left (key z) (dvd_prod_of_mem span hz)
  have restore : x/ramifier x * ramifier x=x := by
    apply Nat.div_mul_cancel
    unfold ramifier; split <;> simp_all
  have h1 : x ≤ ramifier x * G * P := by
    have le := Nat.le_of_dvd (Nat.mul_pos gp pp) dd
    calc
      x = x/ramifier x * ramifier x := restore.symm
      _ ≤ G*P*ramifier x := Nat.mul_le_mul_right _ le
      _ = _ := by ring
  have h2 : P^5 ≤ (16*x)^S.card := by
    change (∏ z ∈ S,span z)^5 ≤ _
    rw [← Finset.prod_pow]
    have b (z : ℕ × ℕ) (hz : z∈S) : span z^5 ≤ 16*x := by
      rw [← (mem_reps.mp (valid z hz)).2.2]
      exact convex_bound _ _
    simpa only [prod_const] using Finset.prod_le_prod' b
  have powle := Nat.pow_le_pow_left h1 5
  rw [mul_pow] at powle
  exact powle.trans (Nat.mul_le_mul_left _ h2)

theorem common_prime {x : ℕ} {S : Finset (ℕ × ℕ)} (nonempty : S.Nonempty)
    (valid : ∀ z∈S, Primitive x z)
    (threshold : (ramifier x)^5*(16*x)^S.card < x^5) :
    ∃ p, p.Prime ∧ p ∣ x ∧ 5 ∣ p-1 ∧ ∀ z∈S, p ∣ key z := by
  have h := common_magnitude nonempty (fun z hz => mem_reps.mpr
    ⟨(valid z hz).pos,(valid z hz).sorted,(valid z hz).value⟩)
  have ne : S.gcd key ≠ 1 := by rintro eq; rw [eq,mul_one] at h; omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
  have all : ∀ z∈S, p ∣ key z := fun _ hz => hd.trans (gcd_dvd hz)
  obtain ⟨z,hz⟩ := nonempty
  have hz' := valid z hz
  have ⟨dvd,_,mod⟩ := part_prime hz'.cop hp (all z hz)
  exact ⟨p,hp,hz'.value ▸ dvd,mod,all⟩

theorem pair_common_bound {x : ℕ} {z w : ℕ × ℕ} (hz : z∈reps x) (hw : w∈reps x) (ne : z≠w) :
    x^3 ≤ 256*(ramifier x)^5*((key z).gcd (key w))^5 := by
  have valid : ∀ t∈({z,w} : Finset _), t∈reps x := by simpa using And.intro hz hw
  have h := common_magnitude (S:={z,w}) (Finset.insert_nonempty ..) valid
  simp [ne,Finset.gcd_insert] at h
  obtain ⟨zp,_,eq⟩ := mem_reps.mp hz
  have xp : 0<x := by rw [← eq]; positivity
  apply Nat.le_of_mul_le_mul_left (c:=x^2) _ (by positivity)
  calc
    x^2*x^3 = x^5 := by ring
    _ ≤ _ := h
    _ = _ := by change (ramifier x * (key z).gcd (key w))^5 * (16*x)^2 = _; ring

theorem four_shared {x : ℕ} {S : Finset (ℕ × ℕ)} (nonempty : S.Nonempty)
    (valid : ∀ z∈S, Primitive x z) (size : S.card≤4) (large : 204800000 < x) :
    ∃ p, p.Prime ∧ p ∣ x ∧ 5 ∣ p-1 ∧ ∀ z∈S, p ∣ key z := by
  apply common_prime nonempty valid
  have ha : ramifier x ≤ 5 := by unfold ramifier; split <;> decide
  calc
    (ramifier x)^5*(16*x)^S.card ≤ 5^5*(16*x)^4 := Nat.mul_le_mul
      (Nat.pow_le_pow_left ha _) (Nat.pow_le_pow_right (by omega) size)
    _ = 204800000*x^4 := by ring
    _ < x*x^4 := Nat.mul_lt_mul_of_pos_right large (by positivity)
    _ = x^5 := by ring

#print axioms Taxicab.FifthPowerFactors.pair_common_bound
#print axioms Taxicab.FifthPowerFactors.four_shared
#print axioms Taxicab.FifthPowerFactors.common_magnitude
#print axioms Taxicab.FifthPowerFactors.common_prime
end Taxicab.FifthPowerFactors
