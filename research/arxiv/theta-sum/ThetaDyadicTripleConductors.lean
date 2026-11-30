import ThetaThreePrimePacking

/-! Products of primes in three disjoint dyadic intervals give distinct missing conductors. -/
open Finset
namespace Arxiv.«2501.03234».ThetaDyadicTripleConductors
open ThetaPairwiseResidueTables (level covers)

def band (k x : ℕ) := Nat.primesLE (2*k*x) \ Nat.primesLE (k*x)
lemma mem_band {p k x : ℕ} : p∈band k x ↔ p.Prime ∧ k*x<p ∧ p≤2*k*x := by
  by_cases pr : p.Prime <;> simp [band,Nat.mem_primesLE,pr]
  omega

abbrev Triple := ℕ × ℕ × ℕ
def triples (x : ℕ) := band 1 x ×ˢ (band 2 x ×ˢ band 4 x)
def product (v : Triple) := v.1*v.2.1*v.2.2
def conductors (x : ℕ) := (triples x).image product

lemma divides {p a b c : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (d : p∣a*b*c) : p=a ∨ p=b ∨ p=c := by
  rcases hp.dvd_mul.mp d with u|w
  · rcases hp.dvd_mul.mp u with u|u
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp ha).mp u)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hb).mp u))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hc).mp w))

theorem injective (x : ℕ) : Set.InjOn product (triples x) := by
  rintro ⟨a,b,c⟩ h ⟨d,e,f⟩ k eq
  change a*b*c=d*e*f at eq
  obtain ⟨ha,hb,hc⟩ := (show a∈band 1 x ∧ b∈band 2 x ∧ c∈band 4 x from
    ⟨(mem_product.mp h).1,(mem_product.mp (mem_product.mp h).2).1,(mem_product.mp (mem_product.mp h).2).2⟩)
  obtain ⟨hd,he,hf⟩ := (show d∈band 1 x ∧ e∈band 2 x ∧ f∈band 4 x from
    ⟨(mem_product.mp k).1,(mem_product.mp (mem_product.mp k).2).1,(mem_product.mp (mem_product.mp k).2).2⟩)
  rw [mem_band] at ha hb hc hd he hf
  have A := divides ha.1 hd.1 he.1 hf.1 (eq ▸ (dvd_mul_right a b).trans (dvd_mul_right (a*b) c))
  have B := divides hb.1 hd.1 he.1 hf.1 (eq ▸ (dvd_mul_left b a).trans (dvd_mul_right (a*b) c))
  have C := divides hc.1 hd.1 he.1 hf.1 (eq ▸ dvd_mul_left c (a*b))
  have ad : a=d := by omega
  have be : b=e := by omega
  have cf : c=f := by omega
  simp only [ad,be,cf]

theorem count (x : ℕ) : (conductors x).card=(band 1 x).card*((band 2 x).card*(band 4 x).card) := by
  rw [conductors,card_image_of_injOn (injective x)]
  simp only [triples,card_product]

theorem properties {H x q : ℕ} (lo : H.sqrt≤x) (big : 8*x≤H) (odd_start : 2≤x)
    (hq : q∈conductors x) : Odd q ∧ 1<q ∧ q∣level H ∧ ¬covers H q ∧ q≤64*x^3 := by
  obtain ⟨⟨a,b,c⟩,v,rfl⟩ := mem_image.mp hq
  have u := mem_band.mp (mem_product.mp v).1
  have w := mem_band.mp (mem_product.mp (mem_product.mp v).2).1
  have z := mem_band.mp (mem_product.mp (mem_product.mp v).2).2
  change a.Prime ∧ 1*x<a ∧ a≤2*1*x at u
  change b.Prime ∧ 2*x<b ∧ b≤2*2*x at w
  change c.Prime ∧ 4*x<c ∧ c≤2*4*x at z
  have ab : a<b := by omega
  have bc : b<c := by omega
  change Odd (a*b*c) ∧ 1<a*b*c ∧ a*b*c∣level H ∧ ¬covers H (a*b*c) ∧ a*b*c≤64*x^3
  have odd : Odd (a*b*c) := ((u.1.odd_of_ne_two (by omega)).mul (w.1.odd_of_ne_two (by omega))).mul (z.1.odd_of_ne_two (by omega))
  refine ⟨odd,?_,ThetaThreePrimePacking.present u.1 w.1 z.1 ab bc (by omega),
    ThetaThreePrimePacking.invisible u.1 w.1 z.1 (by omega) ab bc,?_⟩
  · exact u.1.one_lt.trans_le ((Nat.le_mul_of_pos_right a w.1.pos).trans (Nat.le_mul_of_pos_right _ z.1.pos))
  · calc a*b*c≤(2*1*x)*(2*2*x)*(2*4*x) := Nat.mul_le_mul (Nat.mul_le_mul u.2.2 w.2.2) z.2.2
         _=64*x^3 := by ring

end Arxiv.«2501.03234».ThetaDyadicTripleConductors
#print axioms Arxiv.«2501.03234».ThetaDyadicTripleConductors.count
#print axioms Arxiv.«2501.03234».ThetaDyadicTripleConductors.properties
