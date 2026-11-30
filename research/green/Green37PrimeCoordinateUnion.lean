import Green37ResidueBoxCompression

/-! # Centring congruence classes in a prime-power period -/

open Finset Green37ResidueBoxCompression

namespace Green37PrimeCoordinateUnion

def residue (L d a : ℕ) := (range L).filter fun x => x ≡ a [MOD d]

theorem size (d n a : ℕ) (dp : 0<d) : (residue (d*n) d a).card=n := by
  let f := fun i : ℕ => a%d+d*i
  have eq : residue (d*n) d a=(range n).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨lt,cong⟩ := mem_filter.mp hx
      have xp : x<d*n := mem_range.mp lt
      have div : x/d<n := (Nat.div_lt_iff_lt_mul dp).mpr (by simpa only [Nat.mul_comm n d] using xp)
      refine mem_image.mpr ⟨x/d,mem_range.mpr div,?_⟩
      change a%d+d*(x/d)=x
      rw [←show x%d=a%d from cong,Nat.mod_add_div]
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have less : (i+1)*d ≤ d*n := (Nat.mul_le_mul_right d (mem_range.mp hi)).trans_eq (Nat.mul_comm ..)
      rw [Nat.add_mul,one_mul,Nat.mul_comm i d] at less
      have am := Nat.mod_lt a dp
      refine mem_filter.mpr ⟨mem_range.mpr (show f i<d*n by dsimp [f];omega),?_⟩
      change (a%d+d*i)%d=a%d
      simp
  rw [eq,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel h)),card_range]

theorem nesting (L : ℕ) {d e : ℕ} (de : d ∣ e) : residue L e 0 ⊆ residue L d 0 := by
  intro x hx
  obtain ⟨lt,cong⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨lt,Nat.ModEq.of_dvd de cong⟩

theorem prime_power {I : Type*} (p n : ℕ) (prime : p.Prime) (d a : I → ℕ)
    (period : ∀ i, d i ∣ p^n) :
    Dominated (fun i => residue (p^n) (d i) 0) (fun i => residue (p^n) (d i) (a i)) := by
  apply chain
  · intro i j
    obtain ⟨u,_,ui⟩ := (Nat.dvd_prime_pow prime).mp (period i)
    obtain ⟨v,_,vj⟩ := (Nat.dvd_prime_pow prime).mp (period j)
    rw [ui,vj]
    rcases le_total u v with h|h
    · right;exact nesting _ (pow_dvd_pow _ h)
    · left;exact nesting _ (pow_dvd_pow _ h)
  · intro i
    have pp := pow_pos prime.pos n
    have dp := Nat.pos_of_dvd_of_pos (period i) pp
    obtain ⟨u,eq⟩ := period i
    rw [eq,size _ _ _ dp,size _ _ _ dp]

#print axioms size
#print axioms nesting
#print axioms prime_power

end Green37PrimeCoordinateUnion
