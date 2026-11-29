import HosoyaOddQuadraticForms

/-! The slopes 2 and −1 give the quadratic signs needed by the radical commutators. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Erdos478.FrobeniusCounts
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {n : ℕ} [NeZero n] {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

theorem Layer.disc_slope (L : Layer K n) (h5 : 5∣n) (g : Aut K) :
    g L.disc=(Layer.cycloChar h5 (L.action g).slope:K)*L.disc := by
  obtain ⟨m,ex⟩ := L.exponent g
  have act := L.disc_character h5 ex
  have posneg := quadraticChar_dichotomy (unitAt h5 m).ne_zero
  change Layer.cycloChar h5 m=1 ∨ Layer.cycloChar h5 m= -1 at posneg
  rcases posneg with plus|minus
  · rwa [L.slope_fixed ex (by simpa [plus] using act)]
  · rw [L.slope_reversed ex (by simpa [minus] using act)]
    have eq : Layer.cycloChar h5 (-m)=Layer.cycloChar h5 m := by
      unfold Layer.cycloChar
      rw [unitAt_neg,Units.val_neg,←neg_one_mul (unitAt h5 m).val,map_mul,QuadraticPeriod.char5_neg_one,one_mul]
    rwa [eq]

private def twoSlope {n : ℕ} (odd : Odd n) := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd)

omit [NeZero n] in
private theorem two_at {p : ℕ} [Fact p.Prime] (hp : p∣n) (odd : Odd n) :
    Layer.cycloChar hp (twoSlope odd)=quadraticChar (ZMod p) 2 := by
  change quadraticChar (ZMod p) ((ZMod.castHom hp (ZMod p)) (twoSlope odd).val)=_
  rw [twoSlope,ZMod.coe_unitOfCoprime,map_natCast]
  rfl

omit [NeZero n] in
private theorem neg_at {p : ℕ} [Fact p.Prime] (hp : p∣n) :
    Layer.cycloChar hp (-1)=quadraticChar (ZMod p) (-1) := by
  simp [Layer.cycloChar,unitAt]

private theorem char_two : quadraticChar (ZMod 5) 2= -1 ∧ quadraticChar (ZMod 11) 2= -1 := by
  constructor <;> apply quadraticChar_neg_one_iff_not_isSquare.mpr <;> decide +kernel


theorem imaginary_character (i : K) (hi : i^2= -1) (g : Aut K) :
    g i=((imaginarySign i hi g).val:K)*i := by
  have alt : g i=i ∨ g i= -i := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←map_pow,hi,map_neg,map_one])
  rw [imaginarySign_apply]
  by_cases h : g i=i
  · simp [h]
  · rw [if_neg h,alt.resolve_left h]
    simp

theorem eleven_slope_character (L : Layer K n) (i : K) (hi : i^2= -1)
    (h5 : 5∣n) (h11 : 11∣n) (g : Aut K) :
    g (elevenRoot L i h11)=((imaginarySign i hi g).val:K)*(signProduct h5 h11 (L.action g):K)*elevenRoot L i h11 := by
  unfold elevenRoot
  rw [map_mul,imaginary_character i hi g,L.eleven_character h5 h11 g]
  unfold signProduct
  ring

theorem basic_witnesses [NeZero (4*n)] [NumberField K] [IsGalois ℚ K]
    (Z : Layer K (4*n)) (odd : Odd n) (h5 : 5∣n) (h11 : 11∣n) :
    let L := Z.atDivisor (r:=4) rfl
    let i := imaginary Z
    let u := L.disc
    let v := elevenRoot L i h11
    ∃ g h k : Aut K, (g i=i ∧ g u= -u ∧ g v=v) ∧ (h i= -i ∧ h v=v) ∧ (k i=i ∧ k v= -v) := by
  let L := Z.atDivisor (r:=4) rfl
  let i := imaginary Z
  let I := imaginarySign i (imaginary_sq Z)
  have lifts (z : (ZMod n)ˣ) (s : ℤˣ) :
      ∃ g : Aut K, (L.action g).slope=z ∧ I g=s := by
    obtain ⟨g,eq⟩ := independent_imaginary Z odd h5 ((⟨z,0,0⟩ : Motion n),s)
    exact ⟨g,congrArg (fun q : Motion n × ℤˣ => q.1.slope) eq,congrArg Prod.snd eq⟩
  obtain ⟨g,gs,gi⟩ := lifts (twoSlope odd) 1
  obtain ⟨h,hs,hi⟩ := lifts (-1) (-1)
  obtain ⟨k,ks,ki⟩ := lifts (-1) 1
  have im (x : Aut K) : x i=((I x).val:K)*i := imaginary_character i (imaginary_sq Z) x
  have el (x : Aut K) : x (elevenRoot L i h11)=((I x).val:K)*(signProduct h5 h11 (L.action x):K)*elevenRoot L i h11 :=
    eleven_slope_character L i (imaginary_sq Z) h5 h11 x
  have d5 := (two_at h5 odd).trans char_two.1
  have d11 := (two_at h11 odd).trans char_two.2
  have m5 := (neg_at h5).trans QuadraticPeriod.char5_neg_one
  have m11 := (neg_at h11).trans QuadraticPeriod.char11_neg_one
  refine ⟨g,h,k,⟨?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa [gi] using im g
  · simpa [gs,d5] using L.disc_slope h5 g
  · simpa [gi,signProduct,gs,d5,d11] using el g
  · simpa [hi] using im h
  · simpa [hi,signProduct,hs,m5,m11] using el h
  · simpa [ki] using im k
  · simpa [ki,signProduct,ks,m5,m11] using el k

#print axioms basic_witnesses

#print axioms Layer.disc_slope
end
end Arxiv.«2211.10788».OddHosoyaAction
