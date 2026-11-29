import Green33CharacterExpansions

/-! The product expansion of the primitive-difference indicator.
Its absolute weight is bounded by the classical normalized energy
of the unitary Cayley graph. -/
namespace Green33Primitive
open Finset
open scoped Classical

def units (N:ℕ) [NeZero N]:Finset (ZMod N):=univ.filter IsUnit

theorem units_card (N:ℕ) [NeZero N] : (units N).card=N.totient := by
  have eq:units N=univ.image (fun x:(ZMod N)ˣ=>(x:ZMod N)):=by
    ext x;simp only [units,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h;exact ⟨h.unit,h.unit_spec⟩
    rintro ⟨u,rfl⟩;exact u.isUnit
  rw [eq,card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]

theorem unit_spectrum (N:ℕ) [NeZero N] :
    expansion (fun x:ZMod N=>if x∈units N then 1 else 0)
      ((2:ℝ)^N.primeFactors.card*((N.totient:ℝ)/N)) := by
  let S:=N.primeFactors
  let f (p:ℕ) (x:ZMod N):ℂ:=if p∣x.val then 0 else 1
  have local_exp (p:ℕ) (h:p∈S):expansion (f p) (2*(1-(p:ℝ)⁻¹)):=by
    have pd:=Nat.dvd_of_mem_primeFactors h
    let _ : NeZero p:=⟨(Nat.prime_of_mem_primeFactors h).ne_zero⟩
    let π:ZMod N→+ZMod p:=(ZMod.castHom pd (ZMod p)).toAddMonoidHom
    have e: f p=fun x=>if π x=0 then 0 else 1:=by
      funext x
      have cast:π x=0 ↔ p∣x.val:=by
        change (ZMod.castHom pd (ZMod p)) x=0 ↔ _
        conv_lhs=>rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff]
      simp only [f,cast]
    rw [e];exact expansion_nonzero π
  have eq:(fun x:ZMod N=>if x∈units N then (1:ℂ) else 0)=fun x=>∏ p∈S,f p x:=by
    funext x
    have iff:IsUnit x ↔ x.val.Coprime N:=by rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    by_cases unit:IsUnit x
    · simp only [units,mem_filter,mem_univ,true_and,if_pos unit]
      symm;apply prod_eq_one
      intro p hp;apply if_neg
      intro hit
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,hit,Nat.dvd_of_mem_primeFactors hp⟩) (iff.mp unit)
    have miss:=mt iff.mpr unit
    obtain ⟨p,pr,xd,nd⟩:=Nat.Prime.not_coprime_iff_dvd.mp miss
    simp only [units,mem_filter,mem_univ,true_and,if_neg unit]
    symm;exact prod_eq_zero (pr.mem_primeFactors' nd) (if_pos xd)
  have phi:(N.totient:ℝ)=N*∏ p∈S,(1-(p:ℝ)⁻¹):=by
    simpa [S] using congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors N)
  have cost:(∏ p∈S,(2*(1-(p:ℝ)⁻¹)))=(2:ℝ)^S.card*((N.totient:ℝ)/N):=by
    rw [prod_mul_distrib,prod_const,phi,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne N)]
  rw [eq,←cost];exact expansion_prod S f _ local_exp

#print axioms units_card
#print axioms unit_spectrum
end Green33Primitive
