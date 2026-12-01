import TaxicabQuinticIntersectingSupports
import Mathlib.Combinatorics.SetFamily.LYM

/-! Sperner's bound for primitive unordered representations of a fixed integer. -/
namespace Taxicab.FifthPowerFactors
open Finset

def eligible (x : ℕ) := x.primeFactors.filter fun p => 5 ∣ p-1

def reps (x : ℕ) := ((Icc 1 x) ×ˢ (Icc 1 x)).filter fun z : ℕ × ℕ =>
  z.1 ≤ z.2 ∧ z.1^5+z.2^5=x

def primitiveReps (x : ℕ) := (reps x).filter fun z => z.1.Coprime z.2

theorem mem_reps {x : ℕ} {z : ℕ × ℕ} : z∈reps x ↔
    0<z.1 ∧ z.1≤z.2 ∧ z.1^5+z.2^5=x := by
  simp only [reps,mem_filter,mem_product,mem_Icc]
  have a := Nat.le_pow (a:=z.1) (by decide : 0<5)
  have b := Nat.le_pow (a:=z.2) (by decide : 0<5)
  omega

theorem mem_primitive {x : ℕ} {z : ℕ × ℕ} : z∈primitiveReps x ↔ Primitive x z := by
  rw [primitiveReps,mem_filter,mem_reps]
  exact ⟨fun ⟨⟨p,s,v⟩,c⟩ => ⟨p,s,v,c⟩,fun h => ⟨⟨h.pos,h.sorted,h.value⟩,h.cop⟩⟩

theorem eligible_of_key {x p : ℕ} {z : ℕ × ℕ} (hz : Primitive x z) (hp : p.Prime)
    (d : p ∣ key z) : p∈eligible x := by
  obtain ⟨dvd,_,mod⟩ := part_prime hz.cop hp d
  have large : x≠0 := by rw [← hz.value]; have h := hz.pos; positivity
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hz.value ▸ dvd,large⟩,mod⟩

def support (x : ℕ) (z : ℕ × ℕ) : Finset (eligible x) :=
  univ.filter fun p => p.val ∣ key z

private theorem support_order {x : ℕ} {z w : ℕ × ℕ} (hz : Primitive x z) (hw : Primitive x w)
    (h : support x z ⊆ support x w) : z=w := by
  apply equal_of_support_subset hz hw
  intro p hp hd
  let i : eligible x := ⟨p,eligible_of_key hz hp hd⟩
  have hz' : i∈support x z := mem_filter.mpr ⟨mem_univ _,hd⟩
  exact (mem_filter.mp (h hz')).2

theorem primitive_count (x : ℕ) : (primitiveReps x).card ≤
    (eligible x).card.choose ((eligible x).card/2) := by
  let S := (primitiveReps x).image (support x)
  have inj : Set.InjOn (support x) (primitiveReps x) := by
    intro z hz w hw same
    exact support_order (mem_primitive.mp hz) (mem_primitive.mp hw) (by rw [same])
  have anti : IsAntichain (· ⊆ ·) (S : Set (Finset (eligible x))) := by
    intro A hA B hB ne inc
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hA
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hB
    exact ne (congrArg (support x) (support_order (mem_primitive.mp hz) (mem_primitive.mp hw) inc))
  have size : S.card = (primitiveReps x).card := card_image_of_injOn inj
  simpa only [size,Fintype.card_coe] using anti.sperner

theorem at_least_three {x : ℕ} (h : 2≤(primitiveReps x).card) : 3≤(eligible x).card := by
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp (by omega : 1<(primitiveReps x).card)
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr,dp,dq,dr,mp,mq,mr⟩ :=
    three_primes (mem_primitive.mp hz) (mem_primitive.mp hw) ne
  have zpos := (mem_primitive.mp hz).pos
  have value := (mem_primitive.mp hz).value
  have xp : x≠0 := by rw [← value]; positivity
  have ins (s : ℕ) (prime : s.Prime) (dv : s ∣ x) (mo : 5 ∣ s-1) : s∈eligible x :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,dv,xp⟩,mo⟩
  have sub : {p,q,r} ⊆ eligible x := by
    simpa only [insert_subset_iff,singleton_subset_iff] using
      And.intro (ins p hp dp mp) ⟨ins q hq dq mq,ins r hr dr mr⟩
  simpa [pq,pr,qr] using card_le_card sub

#print axioms Taxicab.FifthPowerFactors.mem_reps
#print axioms Taxicab.FifthPowerFactors.mem_primitive
#print axioms Taxicab.FifthPowerFactors.primitive_count
#print axioms Taxicab.FifthPowerFactors.at_least_three
end Taxicab.FifthPowerFactors
