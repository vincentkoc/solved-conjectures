import Mathlib

/-! Orbit multiplicities visible modulo 61,440 at adjacent coefficient positions. -/
namespace CunninghamChain.CyclicJones
open Finset

def copies (c z : ℤ) : ℕ :=
  if (z-c)%4=0 then 1 else if (z-c)%2=0 then 32 else 64

theorem copies_pos (c z : ℤ) : 0<copies c z := by
  unfold copies
  split_ifs <;> decide

theorem copies_mod (c z : ℤ) : copies (c%4) z=copies c z := by
  unfold copies
  split_ifs <;> omega

private theorem kernel_length (u : ℤ) (k l : ℕ)
    (hk : k<copies 0 u) (hl : l<copies 0 u) (div : 64∣((k:ℤ)-l)*u) : k=l := by
  have reduce : 64∣((k:ℤ)-l)*(u%64) := by
    obtain ⟨b,hb⟩ := div
    refine ⟨b-((k:ℤ)-l)*(u/64),?_⟩
    have eq := Int.emod_add_mul_ediv u 64
    linear_combination ((k:ℤ)-l)*eq + hb
  have tests : ∀ a : Fin 64, ∀ b : Fin 64,
      (b.val:ℤ)<(copies 0 a.val:ℤ) → 64∣(b.val:ℤ)*a.val → b.val=0 := by decide +kernel
  have u0 : 0≤u%64 := by omega
  have ul : (u%64).toNat<64 := by omega
  let a : Fin 64 := ⟨(u%64).toNat,ul⟩
  have ae : (a.val:ℤ)=u%64 := Int.toNat_of_nonneg u0
  have same : copies 0 a.val=copies 0 u := by
    rw [ae]
    unfold copies
    split_ifs <;> omega
  have cap : copies 0 u≤64 := by unfold copies;split_ifs <;> decide
  by_cases kl : l≤k
  · let b : Fin 64 := ⟨k-l,by omega⟩
    have be : (b.val:ℤ)=(k:ℤ)-l := by dsimp [b];omega
    have zero := tests a b (by rw [be,same];omega) (by rwa [be,ae])
    dsimp [b] at zero
    omega
  · let b : Fin 64 := ⟨l-k,by omega⟩
    have be : (b.val:ℤ)=-((k:ℤ)-l) := by dsimp [b];omega
    have zero := tests a b (by rw [be,same];omega) (by rw [be,ae,neg_mul];exact dvd_neg.mpr reduce)
    dsimp [b] at zero
    omega

/-- Positions in a short interval have disjoint marked iterates; the selected
number of iterates at each position depends only on its class modulo four. -/
theorem address_injective {c i j : ℤ} {k l : ℕ} (lo : -960 < i-j) (hi : i-j<960)
    (hk : k<copies c i) (hl : l<copies c j)
    (eq : (i:ZMod 61440)+960*(k:ZMod 61440)*((i:ZMod 61440)-c)=
      (j:ZMod 61440)+960*(l:ZMod 61440)*((j:ZMod 61440)-c)) : i=j ∧ k=l := by
  have cong : ((i+960*(k:ℤ)*(i-c):ℤ):ZMod 61440)=((j+960*(l:ℤ)*(j-c):ℤ):ZMod 61440) := by
    push_cast
    exact eq
  have div := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp cong
  obtain ⟨b,hb⟩ := div
  have diff : j-i=960*((k:ℤ)*(i-c)-l*(j-c)+64*b) := by linear_combination hb
  have id : i=j := by omega
  subst j
  have sub : 64∣((k:ℤ)-l)*(i-c) := by
    refine ⟨-b,?_⟩
    have zz : (k:ℤ)*(i-c)-l*(i-c)+64*b=0 := by omega
    linear_combination zz
  exact ⟨rfl,kernel_length (i-c) k l (by simpa [copies] using hk) (by simpa [copies] using hl) sub⟩

#print axioms address_injective
end CunninghamChain.CyclicJones
