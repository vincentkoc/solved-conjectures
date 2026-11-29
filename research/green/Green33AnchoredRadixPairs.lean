import Green33ApproximateCovers

/-! A seed progression and a radix progression cover the whole fiber.
At strides divisible by Q the low progression can serve several seed arms. -/
namespace Green33AnchoredRepair
open Finset
open scoped Pointwise

def weight (s Q i : ℕ) : ZMod (Q^2) := ((s+i*Q:ℕ):ZMod (Q^2))

theorem unit_weight {s Q l : ℕ} (width : s*l+1=Q) (i : ℕ) : IsUnit (weight s Q i) := by
  unfold weight
  apply (ZMod.isUnit_iff_coprime ..).mpr
  rw [Nat.coprime_pow_right_iff (by decide),Nat.coprime_add_mul_right_left,←width,
    Nat.coprime_mul_left_add_right]
  simp

theorem radix_pair {s Q l : ℕ} [NeZero Q] (width : s*l+1=Q) (i d : ℕ) (pos : 0<d)
    (x : ZMod (Q^2)) : ∃ t<d, ∃ j<Q^2/d+1,
      weight s Q i*(t:ZMod (Q^2))+(weight s Q i*(d:ZMod (Q^2)))*(j:ZMod (Q^2))=x := by
  obtain ⟨u,hu⟩:=unit_weight width i
  let y:ZMod (Q^2):=↑u⁻¹*x
  refine ⟨y.val%d,Nat.mod_lt _ pos,y.val/d,Nat.lt_succ_of_le (Nat.div_le_div_right y.val_lt.le),?_⟩
  calc
    _ = weight s Q i*((y.val%d+d*(y.val/d):ℕ):ZMod (Q^2)) := by push_cast;ring
    _ = weight s Q i*y := by rw [Nat.mod_add_div,ZMod.natCast_zmod_val]
    _ = x := by rw [←hu];simp [y,←mul_assoc]

theorem common_radix (s Q b i : ℕ) :
    weight s Q i*((b*Q:ℕ):ZMod (Q^2))=(s:ZMod (Q^2))*(b*Q) := by
  have z : (Q:ZMod (Q^2))^2=0:=(Nat.cast_pow Q 2).symm.trans (ZMod.natCast_self _)
  unfold weight
  push_cast
  linear_combination (i:ZMod (Q^2))*b*z

variable {M : ℕ+}

/-- Progressions in the product, indexed by their quotient labels. -/
def arms {n : ℕ} (A : Finset (ZMod M)) (w : ZMod M→ZMod n) (length : ZMod M→ℕ) :
    Finset (ZMod n × ZMod M) := A.biUnion fun a=>(range (length a)).image fun j:ℕ=> (w a*(j:ZMod n),a)

theorem mem_arm {n : ℕ} (A : Finset (ZMod M)) (w : ZMod M→ZMod n) (length : ZMod M→ℕ)
    {a : ZMod M} (ha : a∈A) {j : ℕ} (hj : j<length a) :
    (w a*(j:ZMod n),a)∈arms A w length :=
  mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩⟩

theorem arms_card {n : ℕ} (A : Finset (ZMod M)) (w : ZMod M→ZMod n) (length : ZMod M→ℕ) :
    (arms A w length).card≤∑ a∈A,length a := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro a _
  exact card_image_le.trans_eq (card_range _)

#print axioms unit_weight
#print axioms radix_pair
#print axioms common_radix
#print axioms mem_arm
#print axioms arms_card
end Green33AnchoredRepair
