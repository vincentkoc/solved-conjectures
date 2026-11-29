import Erdos478FrequencyBinCapacity

/-! # The three multiplicity bins occupied at a factorial starting index -/
namespace Erdos478.SampleEntropy
open Finset
noncomputable section
variable {Y : Type*} [DecidableEq Y]

abbrev Triple := ℕ × ℕ × ℕ

def tripleKey (I : Finset ℕ) (f : ℕ → Y) (n : ℕ) : Triple :=
  (key I f n,key I f (n+1),key I f (n+2))

def binCount (I : Finset ℕ) := Nat.log 2 I.card+1

theorem cell_capacity (I J : Finset ℕ) (f : ℕ → Y) :
    (J.image (tripleKey I f)).card≤binCount I^3 := by
  let R := range (binCount I)
  have mem (n : ℕ) : key I f n∈R := mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (freq_le I f (f n))))
  have sub : J.image (tripleKey I f)⊆R ×ˢ (R ×ˢ R) := by
    rintro z hz;obtain ⟨n,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem n,mem_product.mpr ⟨mem _,mem _⟩⟩
  calc _ ≤ _ := card_le_card sub
       _ = _ := by simp only [card_product,R,card_range];ring

theorem log_box {t a b c : ℕ} (ht : 0<t) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (bound : t^6≤1331*a^3*b^4*c^4) :
    6*Real.log t≤Real.log 1331+3*Real.log a+4*Real.log b+4*Real.log c := by
  have r : (t:ℝ)^6≤1331*(a:ℝ)^3*(b:ℝ)^4*(c:ℝ)^4 := by exact_mod_cast bound
  have e := Real.log_le_log (by positivity : (0:ℝ)<(t:ℝ)^6) r
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at e
  simpa only [Real.log_pow,Nat.cast_ofNat] using e

#print axioms cell_capacity
#print axioms log_box
end
end Erdos478.SampleEntropy
