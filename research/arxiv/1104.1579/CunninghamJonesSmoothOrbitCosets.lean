import CunninghamJonesPrincipalProgressions
import CunninghamJonesAffineCoefficientCenter
import CunninghamJonesReflectedMarkMass

/-! For a smooth successor, the reflected witness is constant on complete
additive cosets. Its unreduced sum fixes the multiplier sign. -/

namespace CunninghamChain.CyclicJones
open Polynomial Finset
open scoped Polynomial

theorem smooth_coefficient_cosets {a b c j : ℕ} (deg : j+1=30*smoothPart a b c)
    (g : ℤ[X]) (gd : g.natDegree≤j) (gs : g.eval 1=(342:ℤ)+j)
    (corr : g*reflect j g=jonesSumPolynomial 342 j*reflect j (jonesSumPolynomial 342 j)) :
    let H := foldPoly (j+1) g-ones (j+1)
    ∃ C : ZMod (j+1), ∀ z u : ZMod (j+1), H.coeff (z+960*u*(z-C))=H.coeff z := by
  let H := foldPoly (j+1) g-ones (j+1)
  have mass := full_mark_mass g gd gs corr
  have total : ∑ i,H.coeff i=341 := by
    simp only [H,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,ones_coeff,Finset.sum_sub_distrib,
      fold_sum g gd,gs,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    push_cast
    ring
  have cop (d : ℕ) (base : d.Coprime 30) (two : d.Coprime 2) (three : d.Coprime 3)
      (five : d.Coprime 5) : d.Coprime (j+1) := deg ▸ base.mul_right (coprime_smooth two three five a b c)
  have cop₁ := cop 11 (by decide) (by decide) (by decide) (by decide)
  have cop₂ := cop 31 (by decide) (by decide) (by decide) (by decide)
  have copW := cop 341 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,vh⟩ : ∃ v : ℕ, (11:ZMod (j+1))^v=961 := deg ▸ smooth_common_power a b c
  obtain ⟨off,sg,_,tr⟩ := signed_translation H mass cop₁ cop₂ vh.symm
    (show (961:ZMod (j+1))=31^2 by norm_num)
  have ut : IsUnit (961:ZMod (j+1)) := vh ▸ ((ZMod.isUnit_iff_coprime 11 (j+1)).mpr cop₁).pow v
  obtain ⟨C,inv⟩ := centered_multiplier H ut ((ZMod.isUnit_iff_coprime 341 (j+1)).mpr copW) total tr
  refine ⟨C,?_⟩
  intro z u
  have powers (n : ℕ) : ∃ k : ℕ, (961:ZMod (j+1))^k=1+960*(n:ZMod _) := deg ▸ principal_961 a b c n
  obtain ⟨k,eq⟩ := powers u.val
  have step := inv k z
  rw [eq,ZMod.natCast_zmod_val] at step
  convert step using 2 <;> ring

/-- A whole reduction fibre lies in the coefficient's coset whenever the
integer step's gcd with the period divides the quotient modulus. -/
theorem fibre_constant {N Q : ℕ} [NeZero N] (dv : Q∣N) {C z : ℤ}
    (H : Cyc ℤ N) (inv : ∀ x u : ZMod N,H.coeff (x+960*u*(x-C))=H.coeff x)
    (hit : Int.gcd (960*(z-C)) (N:ℤ) ∣ Q) {i : ZMod N}
    (eq : ZMod.castHom dv (ZMod Q) i=ZMod.castHom dv (ZMod Q) (z:ZMod N)) :
    H.coeff i=H.coeff (z:ZMod N) := by
  let δ : ℤ := 960*(z-C)
  have step : (Int.gcd δ (N:ℤ):ℤ)∣(Q:ℤ) := by exact_mod_cast hit
  obtain ⟨v,hv⟩ := step
  have proj : ((i.val:ℤ):ZMod Q)=(z:ZMod Q) := by
    have hi : ZMod.castHom dv (ZMod Q) i=(i.val:ZMod Q) := by
      conv_lhs => rw [←ZMod.natCast_zmod_val i]
      rw [map_natCast]
    simpa only [Int.cast_natCast] using hi.symm.trans (eq.trans (map_intCast ..))
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp proj
  obtain ⟨k,hk⟩ := d
  have bez := Int.gcd_eq_gcd_ab δ (N:ℤ)
  let w := -(Int.gcdA δ (N:ℤ))*v*k
  have rel : (i.val:ℤ)=z+δ*w-(N:ℤ)*Int.gcdB δ (N:ℤ)*v*k := by
    dsimp [w]
    rw [hv,bez] at hk
    linear_combination -hk
  have cast := congrArg (fun x : ℤ => (x:ZMod N)) rel
  push_cast at cast
  simp only [ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,sub_zero] at cast
  have addr : i=(z:ZMod N)+960*(w:ZMod N)*((z:ZMod N)-C) := by
    rw [cast]
    dsimp [δ]
    push_cast
    ring
  rw [addr,inv]

#print axioms smooth_coefficient_cosets
#print axioms fibre_constant
end CunninghamChain.CyclicJones
