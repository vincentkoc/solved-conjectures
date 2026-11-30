import Green37PrimeCoordinateUnion

/-! # Centring any finite union of congruence classes in a common period -/

open Finset Green37ResidueBoxCompression Green37PrimeCoordinateUnion

namespace Green37CoprimeResidueProducts

def split (m n x : ℕ) := (x%m,x%n)

theorem dimension {m n d : ℕ} (cop : m.Coprime n) (period : d ∣ m*n) (a x : ℕ) :
    x ≡ a [MOD d] ↔ x%m ≡ a [MOD d.gcd m] ∧ x%n ≡ a [MOD d.gcd n] := by
  have eq := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime cop).mpr period
  have cd : (d.gcd m).Coprime (d.gcd n) := cop.gcd_both d d
  have left := (Nat.mod_modEq x m).of_dvd (d.gcd_dvd_right m)
  have right := (Nat.mod_modEq x n).of_dvd (d.gcd_dvd_right n)
  constructor
  · intro h
    exact ⟨left.trans (h.of_dvd (d.gcd_dvd_left m)),right.trans (h.of_dvd (d.gcd_dvd_left n))⟩
  · rintro ⟨l,r⟩
    rw [←eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul cd).mp ⟨left.symm.trans l,right.symm.trans r⟩

theorem injective {m n : ℕ} (cop : m.Coprime n) {x y : ℕ} (hx : x < m*n) (hy : y < m*n)
    (eq : split m n x=split m n y) : x=y := by
  have a : x ≡ y [MOD m] := congrArg Prod.fst eq
  have b : x ≡ y [MOD n] := congrArg Prod.snd eq
  have c := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨a,b⟩
  change x%(m*n)=y%(m*n) at c
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at c

theorem box {m n d : ℕ} (mp : 0 < m) (np : 0 < n) (cop : m.Coprime n) (period : d ∣ m*n) (a : ℕ) :
    (residue (m*n) d a).image (split m n)=
      residue m (d.gcd m) a ×ˢ residue n (d.gcd n) a := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨l,r⟩ := (dimension cop period a x).mp (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ mp),l⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ np),r⟩⟩
  · intro hv
    obtain ⟨left,right⟩ := mem_product.mp hv
    obtain ⟨lt,l⟩ := mem_filter.mp left
    obtain ⟨rt,r⟩ := mem_filter.mp right
    let t := Nat.chineseRemainder cop v.1 v.2
    have x : (t:ℕ)%m=v.1 := Eq.trans t.2.1 (Nat.mod_eq_of_lt (mem_range.mp lt))
    have y : (t:ℕ)%n=v.2 := Eq.trans t.2.2 (Nat.mod_eq_of_lt (mem_range.mp rt))
    have ok : (t:ℕ) ≡ a [MOD d] := (dimension cop period a t).mpr (by rw [x,y];exact ⟨l,r⟩)
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul cop _ _ mp.ne' np.ne'),ok⟩,
      Prod.ext x y⟩

theorem cardinal {I : Type*} {m n : ℕ} (mp : 0 < m) (np : 0 < n) (cop : m.Coprime n)
    (d a : I → ℕ) (period : ∀ i, d i ∣ m*n) (S : Finset I) :
    (S.biUnion (fun i => residue (m*n) (d i) (a i))).card =
      (S.biUnion (fun i => residue m ((d i).gcd m) (a i) ×ˢ residue n ((d i).gcd n) (a i))).card := by
  classical
  let U := S.biUnion fun i => residue (m*n) (d i) (a i)
  have bound {x : ℕ} (h : x∈U) : x < m*n := by
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp h
    exact mem_range.mp (mem_filter.mp hx).1
  have size : (U.image (split m n)).card=U.card :=
    card_image_of_injOn (fun _ hx _ hy e => injective cop (bound hx) (bound hy) e)
  refine size.symm.trans ?_
  dsimp only [U]
  rw [biUnion_image]
  simp_rw [box mp np cop (period _) _]

theorem center {I : Type*} (L : ℕ) (d a : I → ℕ) (period : ∀ i, d i ∣ L) :
    Dominated (fun i => residue L (d i) 0) (fun i => residue L (d i) (a i)) := by
  induction L using Nat.recOnPrimeCoprime generalizing d a with
  | zero => intro S;simp [residue]
  | prime_pow p n hp => exact prime_power p n hp d a period
  | coprime m n hm hn cop ih₁ ih₂ =>
    have x := ih₁ (fun i => (d i).gcd m) a (fun i => (d i).gcd_dvd_right m)
    have y := ih₂ (fun i => (d i).gcd n) a (fun i => (d i).gcd_dvd_right n)
    intro S
    rw [cardinal (by omega : 0 < m) (by omega : 0 < n) cop d (fun _ => 0) period,
      cardinal (by omega : 0 < m) (by omega : 0 < n) cop d a period]
    exact Green37ResidueBoxCompression.product x y S

#print axioms dimension
#print axioms injective
#print axioms box
#print axioms cardinal
#print axioms center

end Green37CoprimeResidueProducts
