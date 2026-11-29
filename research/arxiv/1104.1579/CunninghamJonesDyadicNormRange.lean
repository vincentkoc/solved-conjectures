import CunninghamJonesDyadicPellIndex
import CunninghamJonesPellResidueCertificate

/-! An exponential separation for all dyadic solutions and a certified range from the solution at exponent six. -/
namespace CunninghamChain.JonesPellGap

theorem norm_exponent_gap {h l u v : ℕ} (base : 3 ≤ h) (lt : h < l)
    (aa : 3*u^2=(2^h)^2+11) (bb : 3*v^2=(2^l)^2+11) : 2^(h-1) < h+l := by
  obtain ⟨i,pos,small,dv,_⟩ := dyadic_pell_index (by omega : 2 ≤ h) lt aa bb
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le base
  have h := pell_dyadic_rank s i (by simpa only [Nat.add_comm s 3] using dv)
  exact (Nat.le_of_dvd pos (by simpa only [show 3+s-1=s+2 by omega] using h)).trans_lt small

private theorem small_exponents {l v : ℕ} (lo : 2 ≤ l) (lt : l < 256) (eq : 3*v^2=(2^l)^2+11) :
    l=2 ∨ l=3 ∨ l=6 := by
  let f (i : ℕ) := ((2^i)^2+11)/3
  have cert : ∀ i : Fin 256,2 ≤ i.val → (f i.val).sqrt^2=f i.val → i.val=2 ∨ i.val=3 ∨ i.val=6 := by decide +kernel
  have e : f l=v^2 := by dsimp [f];omega
  exact cert ⟨l,lt⟩ lo (by simp [e,pow_two,Nat.sqrt_eq])

theorem dyadic_norm_classification {l v : ℕ} (lo : 2 ≤ l) (eq : 3*v^2=(2^l)^2+11) :
    l=2 ∨ l=3 ∨ l=6 ∨ plusIndex < l+6 := by
  by_cases lt : l < 256
  · rcases small_exponents lo lt eq with h|h|h <;> simp [h]
  obtain ⟨i,_,bound,_,div⟩ := dyadic_pell_index (h:=6) (u:=37) (by decide) (by omega) (by decide) eq
  have d : (modulus:ℤ)∣(2:ℤ)^l := by
    change ((2^256:ℕ):ℤ)∣(2:ℤ)^l
    exact_mod_cast (pow_dvd_pow (2:ℕ) (show 256 ≤ l by omega))
  have floor : plusIndex ≤ i := by
    apply index_floor
    rcases div with p|m
    · left
      have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (d.trans p)
      push_cast at z
      norm_num1 at z
      exact z
    · right
      have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (d.trans m)
      push_cast at z
      norm_num1 at z
      exact z
  exact Or.inr (Or.inr (Or.inr (by omega)))

#print axioms norm_exponent_gap
#print axioms dyadic_norm_classification
end CunninghamChain.JonesPellGap
