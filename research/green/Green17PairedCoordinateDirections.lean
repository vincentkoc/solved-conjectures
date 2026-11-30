import Green17PairedCoordinateFibre
import Green17PolynomialColourDirections

/-! # The exact affine-fibre counts attaining the factor four per equation -/

namespace Green17PairedCoordinateDirections

open Finset MvPolynomial Green17 Green17PairedCoordinateFibre Green17OrderedDirectionCount

variable (r t : ℕ)

def freeBits : Finset (Fin (r+r+t) → Bool) :=
  univ.filter fun b => ∀ i, b (left r t i)=false ∧ b (right r t i)=false

theorem free_size : (freeBits r t).card=2^t := by
  classical
  have h : (freeBits r t).card=(univ : Finset (Fin t → Bool)).card := by
    apply card_nbij' (fun b i => b (tail r t i)) (fun z => pack r t (fun _ => false) (fun _ => false) z)
    · exact fun _ _ => mem_univ _
    · intro z _
      exact mem_filter.mpr ⟨mem_univ _,fun i => by
        simp only [pack,left,right,Fin.append_left,Fin.append_right,and_self]⟩
    · intro b hb
      have h := (mem_filter.mp hb).2
      have l : (fun i => b (left r t i))=fun _ => false := funext fun i => (h i).1
      have rr : (fun i => b (right r t i))=fun _ => false := funext fun i => (h i).2
      have rebuilt := recover r t b
      rw [l,rr] at rebuilt
      exact rebuilt
    · intro z _
      funext i
      simp only [pack,tail,Fin.append_right]
  simpa using h

theorem pair_zero (b : Fin (r+r+t) → Bool) (i : Fin r) :
    eval (dir b) (form r t i)=0 ↔ b (left r t i)=false ∧ b (right r t i)=false := by
  cases h : b (left r t i) <;> cases h' : b (right r t i) <;> simp [form,dir,h,h']
  decide

theorem translated {x : Fin (r+r+t) → ZMod 3} (hx : x ∈ fibre r t) :
    good (fibre r t) x=freeBits r t := by
  ext b
  have ha := (mem_fibre r t x).mp hx
  constructor
  · intro hb
    have y := (mem_fibre r t _).mp (mem_filter.mp hb).2.1
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun i => (pair_zero r t b i).mp ?_⟩
    have a := ha i
    have v := y i
    simp [form] at a v ⊢
    linear_combination v-a
  · intro hb
    have hh := (mem_filter.mp hb).2
    have l (i : Fin r) : dir b (left r t i)=0 := by simp [dir,(hh i).1]
    have rr (i : Fin r) : dir b (right r t i)=0 := by simp [dir,(hh i).2]
    have h := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩,
      mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩⟩ <;> simp [l,rr,h]

theorem exact_count : numRestrictedAPs (fibre r t)=3^(r+t)*(2^t-1) := by
  have eq := full_count (fibre r t)
  have sums : ∑ x ∈ fibre r t, (good (fibre r t) x).card = (fibre r t).card*2^t := by
    calc
      _ = ∑ _x ∈ fibre r t, 2^t := sum_congr rfl (fun x hx => by rw [translated r t hx,free_size])
      _ = _ := by simp
  rw [sums,fibre_size] at eq
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem sharp : (fibre r t).card*2^(r+r+t)=(numRestrictedAPs (fibre r t)+(fibre r t).card)*2^(2*r) := by
  have eq := full_count (fibre r t)
  rw [←eq]
  have sums : ∑ x ∈ fibre r t, (good (fibre r t) x).card = (fibre r t).card*2^t := by
    calc
      _ = ∑ _x ∈ fibre r t, 2^t := sum_congr rfl (fun x hx => by rw [translated r t hx,free_size])
      _ = _ := by simp
  rw [sums,two_mul,pow_add (2:ℕ) (r+r) t]; ring

end Green17PairedCoordinateDirections

#print axioms Green17PairedCoordinateDirections.freeBits
#print axioms Green17PairedCoordinateDirections.free_size
#print axioms Green17PairedCoordinateDirections.pair_zero
#print axioms Green17PairedCoordinateDirections.translated
#print axioms Green17PairedCoordinateDirections.exact_count
#print axioms Green17PairedCoordinateDirections.sharp
