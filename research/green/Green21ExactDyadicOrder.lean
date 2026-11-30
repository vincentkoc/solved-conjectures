import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! # Exact dyadic order of a congruence class of nonzero integers -/

namespace Green21ExactDyadicOrder

abbrev ord (z : ℤ) := padicValInt 2 z

theorem divides {s : ℕ} {z : ℤ} : (2:ℤ)^s ∣ z ↔ z=0 ∨ s≤ord z :=
  padicValInt_dvd_iff (p := 2) s z

theorem exact_order {z : ℤ} (hz : z≠0) : (2:ℤ)^(ord z) ∣ z ∧ ¬(2:ℤ)^(ord z+1) ∣ z := by
  simp [divides,hz]

theorem identify {z : ℤ} {e : ℕ} (h : (2:ℤ)^e∣z) (g : ¬(2:ℤ)^(e+1)∣z) :
    z≠0 ∧ ord z=e := by
  rw [divides] at h g
  omega

theorem transfer {y z : ℤ} (hy : y≠0) (cong : (2:ℤ)^(ord y+1) ∣ z-y) :
    z≠0 ∧ ord z=ord y := by
  have h := exact_order hy
  have div : (2:ℤ)^ord y ∣ (2:ℤ)^(ord y+1) := pow_dvd_pow _ (by omega)
  apply identify
  · simpa using dvd_add (div.trans cong) h.1
  · intro u
    exact h.2 (by simpa using dvd_sub u cong)

theorem of_product {x y : ℤ} (hx : x≠0) (hy : y≠0) :
    ord (x*y)=ord x+ord y := padicValInt.mul hx hy

theorem pow_order (v : ℕ) : ord ((2:ℤ)^v)=v := by
  induction v with
  | zero => simp [ord,padicValInt]
  | succ v ih =>
    rw [pow_succ,of_product (by positivity) (by norm_num),ih]
    have h : ord 2=1 := padicValInt_self (p := 2)
    rw [h]

theorem unit_factor {x : ℤ} (hx : x≠0) : ∃ u : ℤ, x=(2:ℤ)^(ord x)*u ∧ ¬2∣u := by
  obtain ⟨u,hu⟩ := (exact_order hx).1
  refine ⟨u,hu,?_⟩
  rintro ⟨b,hb⟩
  apply (exact_order hx).2
  refine ⟨b,?_⟩
  calc
    x = (2:ℤ)^(ord x)*u := hu
    _ = _ := by rw [hb,pow_succ]; ring

theorem odd_order {u : ℤ} (hu : ¬2∣u) : u≠0 ∧ ord u=0 :=
  identify (by simp) (by simpa using hu)

end Green21ExactDyadicOrder

#print axioms Green21ExactDyadicOrder.transfer
#print axioms Green21ExactDyadicOrder.unit_factor
