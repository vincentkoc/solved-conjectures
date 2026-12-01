import HosoyaSlopeQuarticSign

/-! The full finite Galois image is cut out by two explicit bits on
the three exceptional CRT components at 4, 5 and 11. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction Erdos478.FrobeniusCounts DicksonModels Polynomial
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def bit {n : ℕ} (two : 2∣n) (M : Motion n) (b : Bool) : ZMod 2 :=
  (M.reduce two).apply b 0

variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

theorem offset_zero (h4 : 4∣n) (h5 : 5∣n) (h11 : 11∣n) (g : Aut K) (b : Bool) :
    bit ((by decide : 2∣4).trans h4) (L.action g) b=0 ↔ componentSign h4 h5 h11 (L.action g) b=1 := by
  let two := (by decide : 2∣4).trans h4
  let low := L.atDivisor (Nat.div_mul_cancel two)
  let z := low.node b 0
  let i := fourthRoot L h4
  let v := elevenRoot L i h11
  let y := if b then 7*v else i
  let c := componentSign h4 h5 h11 (L.action g) b
  have hi := fourth_sq L h4
  have hv := elevenRoot_sq L i hi h11
  have h : z^2=y^2 := by
    have root := low.node_root b 0
    cases b <;> norm_num [model,dickson_two,IsRoot] at root
    · change (low.node false 0)^2=i^2
      rw [hi];linear_combination root
    · change (low.node true 0)^2=(7*v)^2
      rw [mul_pow,hv];linear_combination root
  have nz : y≠0 := by
    cases b
    · change i≠0
      intro e;change i^2= -1 at hi;rw [e] at hi;norm_num at hi
    · change 7*v≠0
      refine mul_ne_zero (by norm_num) ?_
      intro e;change v^2=11 at hv;rw [e] at hv;norm_num at hv
  have moved : g y=(c:K)*y := by
    cases b
    · exact fourth_slope L h4 h5 h11 g
    · change g (7*v)=_* (7*v)
      rw [map_mul,map_ofNat,show g v=(componentSign h4 h5 h11 (L.action g) true:K)*v from eleven_slope L h4 h5 h11 g]
      dsimp [c];ring
  have same : g z=z ↔ g y=y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with plus|minus
    · rw [plus]
    · simp [minus]
  calc
    _ ↔ (low.action g).apply b 0=0 := by unfold bit;rw [←L.action_reduce (Nat.div_mul_cancel two) two]
    _ ↔ g z=z := by rw [←low.node_injective b |>.eq_iff];exact (low.action_spec g b 0) ▸ Iff.rfl
    _ ↔ g y=y := same
    _ ↔ c=1 := by rw [moved,mul_eq_right₀ nz];norm_cast

theorem bit_ext : ∀ x y : ZMod 2,(x=0 ↔ y=0) → x=y := by decide

variable [NumberField K] [IsGalois ℚ K] {m : ℕ} [NeZero (2*m)] (Z : Layer K (2*m))

theorem image_iff (level : 220∣2*m) (M : Motion (2*m)) :
    M∈Z.action.range ↔ ∀ b,bit (dvd_mul_right 2 m) M b=0 ↔
      componentSign ((by decide : 4∣220).trans level) ((by decide : 5∣220).trans level)
        ((by decide : 11∣220).trans level) M b=1 := by
  obtain ⟨g,hg⟩ := Z.all_slopes M.slope
  let two := dvd_mul_right 2 m
  have eq (b : Bool) : componentSign ((by decide : 4∣220).trans level) ((by decide : 5∣220).trans level)
        ((by decide : 11∣220).trans level) M b=componentSign ((by decide : 4∣220).trans level) ((by decide : 5∣220).trans level)
          ((by decide : 11∣220).trans level) (Z.action g) b := by simp [componentSign,hg]
  have bits (b : Bool) := offset_zero Z ((by decide : 4∣220).trans level)
    ((by decide : 5∣220).trans level) ((by decide : 11∣220).trans level) g b
  rw [Z.same_slope_mem level (show Z.action g∈Z.action.range from ⟨g,rfl⟩) hg.symm]
  have extbits : Motion.offsetParity two M=Motion.offsetParity two (Z.action g) ↔
      ∀ b,bit two M b=bit two (Z.action g) b := by
    simp [Bool.forall_bool,bit,Motion.apply,Motion.offsetParity,Motion.reduce,Prod.ext_iff]
  rw [extbits]
  constructor
  · intro all b
    rw [all b,eq b];exact bits b
  · intro all b
    apply bit_ext
    rw [all b,bits b,eq b]

#print axioms offset_zero
#print axioms image_iff
end
end Arxiv.«2211.10788».NormEuler
