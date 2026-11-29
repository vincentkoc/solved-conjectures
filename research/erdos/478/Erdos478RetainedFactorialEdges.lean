import Erdos478SignedProductOptimum
import Erdos478FactorialSignedCoverage

/-! # Signed product coverage from the adjacent pairs retained in a set of factorial indices -/
namespace Erdos478.RetainedFactorials

open Finset SignedProducts ParityProducts
variable {p : ℕ} [Fact p.Prime]

def parityImage (p : ℕ) (J : Finset ℕ) (b : ℕ) := (J.filter (fun i => i%2=b)).image (fun i => (i.factorial : ZMod p))

def image (p : ℕ) (J : Finset ℕ) := J.image (fun i => (i.factorial : ZMod p))

def mixed (p : ℕ) [Fact p.Prime] (J : Finset ℕ) := products (parityImage p J 0) (parityImage p J 1)

def Edges (p : ℕ) [Fact p.Prime] (J : Finset ℕ) : Finset (ZMod p) :=
  univ.filter (fun x => x≠0 ∧ x.val∈J ∧ x.val-1∈J)

def Closed (p : ℕ) (J : Finset ℕ) := ∀ i∈J,p-1-i∈J

omit [Fact p.Prime] in
theorem image_union (J : Finset ℕ) : parityImage p J 0∪parityImage p J 1=image p J := by
  ext x
  simp only [parityImage,image,mem_union,mem_image,mem_filter]
  constructor
  · rintro (⟨i,⟨hi,_⟩,eq⟩|⟨i,⟨hi,_⟩,eq⟩) <;> exact ⟨i,hi,eq⟩
  · rintro ⟨i,hi,eq⟩
    rcases (show i%2=0 ∨ i%2=1 by omega) with h|h
    · exact Or.inl ⟨i,⟨hi,h⟩,eq⟩
    · exact Or.inr ⟨i,⟨hi,h⟩,eq⟩

omit [Fact p.Prime] in
theorem subset_parity {J : Finset ℕ} (domain : J⊆range p) (b : ℕ) : parityImage p J b⊆parityValues p b := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_parity.mpr ⟨i,mem_range.mp (domain (mem_filter.mp hi).1),(mem_filter.mp hi).2,rfl⟩

theorem reflected {J : Finset ℕ} (hp : p%2=1) (domain : J⊆range p) (closed : Closed p J) :
    Reflected (parityImage p J 0) (parityImage p J 1) := by
  have test (b : ℕ) {x : ZMod p} (hx : x∈parityImage p J b) :
      (if b=0 then -x⁻¹ else x⁻¹)∈parityImage p J b := by
    have nz := no_zero (subset_parity domain b hx)
    obtain ⟨i,mem,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hb⟩ := mem_filter.mp mem
    have lt := mem_range.mp (domain hi)
    refine mem_image.mpr ⟨p-1-i,mem_filter.mpr ⟨closed i hi,by omega⟩,?_⟩
    have r := reflected_factorials i lt
    by_cases he : b=0
    · rw [if_pos he]
      have parity : Even i := Nat.even_iff.mpr (by omega)
      apply mul_left_cancel₀ nz
      rw [r,pow_succ,parity.neg_one_pow,one_mul,mul_neg,mul_inv_cancel₀ nz]
    · rw [if_neg he]
      have parity : Odd i := Nat.odd_iff.mpr (by omega)
      apply mul_left_cancel₀ nz
      rw [r,pow_succ,parity.neg_one_pow,neg_mul_neg,one_mul,mul_inv_cancel₀ nz]
  exact ⟨fun hx => test 0 hx,fun hx => test 1 hx⟩

theorem free {J : Finset ℕ} (hp : p%2=1) (domain : J⊆range p) :
    ∀ x∈parityImage p J 0∪parityImage p J 1,-x≠x := by
  intro x hx
  have nz : x≠0 := (mem_union.mp hx).elim (fun h => no_zero (subset_parity domain _ h))
    (fun h => no_zero (subset_parity domain _ h))
  have pp := (Fact.out : p.Prime).two_le
  have ht : (2:ZMod p)≠0 := fun eq => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq))
  intro eq
  have z : 2*x=0 := by rw [two_mul];simpa only [eq] using neg_add_cancel x
  exact (mul_ne_zero ht nz) z

theorem edge_neg {J : Finset ℕ} (closed : Closed p J) {x : ZMod p} (h : x∈Edges p J) : -x∈Edges p J := by
  obtain ⟨_,nz,a,b⟩ := mem_filter.mp h
  let : NeZero x := ⟨nz⟩
  have lt := x.val_lt
  have pos := ZMod.val_pos.mpr nz
  refine mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr nz,?_,?_⟩ <;> rw [ZMod.val_neg_of_ne_zero]
  · exact (show p-1-(x.val-1)=p-x.val by omega) ▸ closed _ b
  · exact (show p-1-x.val=p-x.val-1 by omega) ▸ closed _ a

theorem edge_mixed {J : Finset ℕ} (hp : p%2=1) (domain : J⊆range p) (closed : Closed p J)
    {x : ZMod p} (h : x∈Edges p J) :
    (x.val%2=0 → x∈mixed p J) ∧ (x.val%2=1 → x⁻¹∈mixed p J) := by
  obtain ⟨_,nz,a,b⟩ := mem_filter.mp h
  let i := x.val
  have pos : 0 < i := ZMod.val_pos.mpr nz
  have vals (j : ℕ) (hj : j∈J) : (j.factorial : ZMod p)∈parityImage p J (j%2) :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩,rfl⟩
  have now := vals i a
  have prev := vals (i-1) b
  have step : (i.factorial : ZMod p)=(i:ZMod p)*((i-1).factorial:ZMod p) := by
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [eq,Nat.factorial_succ,Nat.cast_mul,Nat.succ_sub_one]
  have posPrev := no_zero (subset_parity domain _ prev)
  have refl := reflected hp domain closed
  constructor
  · intro he
    change i%2=0 at he
    rw [he] at now
    rw [show (i-1)%2=1 by omega] at prev
    refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨now,refl.odd_mem prev⟩,?_⟩
    change (i.factorial:ZMod p)*((i-1).factorial:ZMod p)⁻¹=x
    rw [step,mul_inv_cancel_right₀ posPrev,ZMod.natCast_zmod_val]
  · intro ho
    change i%2=1 at ho
    rw [ho] at now
    rw [show (i-1)%2=0 by omega] at prev
    refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨prev,refl.odd_mem now⟩,?_⟩
    change ((i-1).factorial:ZMod p)*(i.factorial:ZMod p)⁻¹=x⁻¹
    rw [step,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ posPrev,one_mul,ZMod.natCast_zmod_val]

#print axioms reflected
#print axioms edge_neg
#print axioms edge_mixed
end Erdos478.RetainedFactorials
