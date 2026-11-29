import Green33TilingSieveDiscrepancy
import Green33TilingDivisorExclusion
import Green33TilingFiberCensus

/-! Convert kernel discrepancies to a bound for all units of a
cyclic group by inclusion-exclusion over distinct prime divisors. -/
namespace Green33TotientObstruction
open Finset Green33TilingObstruction
open scoped Classical

private theorem inf_mem {G I:Type*} [Fintype G] [DecidableEq G] (S:Finset I) (P:I→Finset G) (x:G) :
    x∈S.inf P ↔ ∀ i∈S,x∈P i := by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S ne ih=>simp [ih]

/-- The unit locus is the complement of the prime-divisor classes,
and every intersection of those classes is a quotient kernel. -/
theorem unit_kernel_system (N:ℕ) [NeZero N] :
    ∃ P:ℕ→Finset (ZMod N),
      (∀ x,x∈N.primeFactors.inf (fun p=>(P p)ᶜ) ↔ IsUnit x) ∧
      (N.primeFactors.inf (fun p=>(P p)ᶜ)).card=N.totient ∧
      ∀ D∈N.primeFactors.powerset,∃ d:ℕ,∃ _pos:0<d,∃ div:d∣N,
        ∀ x:ZMod N,x∈D.inf P ↔ residue div x=0 := by
  let P (p:ℕ):Finset (ZMod N):=univ.filter (fun x=>p∣x.val)
  let U:=N.primeFactors.inf (fun p=>(P p)ᶜ)
  have free (x:ZMod N):x∈U ↔ IsUnit x:=by
    rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    rw [show x∈U ↔ ∀ p∈N.primeFactors,x∈(P p)ᶜ from inf_mem ..]
    simp only [P,mem_compl,mem_filter,mem_univ,true_and]
    constructor
    · intro clean
      by_contra h
      obtain ⟨p,pp,pd,nd⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
      exact clean p (pp.mem_primeFactors' nd) pd
    intro cop p hp pd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,pd,Nat.dvd_of_mem_primeFactors hp⟩) cop
  have eq:U=univ.image (fun u:(ZMod N)ˣ=>(u:ZMod N)):=by
    ext z;rw [free]
    constructor
    · intro h;exact mem_image.mpr ⟨h.unit,mem_univ _,h.unit_spec⟩
    rintro h;obtain ⟨u,_,rfl⟩:=mem_image.mp h;exact u.isUnit
  have card:U.card=N.totient:=by rw [eq,card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
  refine ⟨P,free,card,?_⟩
  intro D h
  let d:=∏ p∈D,p
  have primes (p:ℕ) (hp:p∈D):p.Prime:=Nat.prime_of_mem_primeFactors (mem_powerset.mp h hp)
  have pos:0<d:=prod_pos (fun p hp=>(primes p hp).pos)
  have iff (a:ℕ):d∣a ↔ ∀ p∈D,p∣a:=by
    constructor
    · exact fun div p hp=>(dvd_prod_of_mem (fun i:ℕ=>i) hp).trans div
    apply Finset.prod_dvd_of_isRelPrime
    intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes p hp) (primes q hq)).mpr ne)
  have div:d∣N:=(iff N).mpr (fun p hp=>Nat.dvd_of_mem_primeFactors (mem_powerset.mp h hp))
  have congru (x:ZMod N): residue div x=0 ↔ d∣x.val:=by
    change (ZMod.castHom div (ZMod d)) x=0 ↔ _
    conv_lhs=>rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff]
  have classEq (x:ZMod N):x∈D.inf P ↔ residue div x=0:=by
    rw [inf_mem,congru,iff]
    simp [P]
  exact ⟨d,pos,div,classEq⟩

theorem nonunit_sieve (N:ℕ) [NeZero N] (E:Finset (ZMod N)) (C:ℕ) (no:∀ z∈E,¬IsUnit z)
    (balance:|2*(E.card:ℤ)-N|≤2)
    (bounds:∀ d:ℕ,(pos:0<d) → (div:d∣N) →
       |2*((E.filter (fun x=>residue div x=0)).card:ℤ)-(fiberMass (residue div) 0:ℤ)|≤C) :
    N.totient+C≤2^N.primeFactors.card*C+2 := by
  obtain ⟨P,free,card,system⟩:=unit_kernel_system N
  let U:=N.primeFactors.inf (fun p=>(P p)ᶜ)
  have miss:Disjoint E U:=by
    rw [disjoint_left];intro x h u;exact no x h ((free x).mp u)
  have bound (D:Finset ℕ) (h:D∈N.primeFactors.powerset) :
      |2*((E∩D.inf P).card:ℤ)-((D.inf P).card:ℤ)|≤C:=by
    obtain ⟨d,pos,div,classEq⟩:=system D h
    have e:E∩D.inf P=E.filter (fun x=>residue div x=0):=by ext x;simp [classEq]
    have j:(D.inf P).card=fiberMass (residue div) 0:=by
      rw [←card_fiberMass,Fintype.card_subtype]
      apply congrArg Finset.card;ext x;simp [classEq]
    rw [e,j];exact bounds d pos div
  let loss (D:Finset ℕ):ℤ:=if D=∅ then 2 else C
  have fine (D:Finset ℕ) (hd:D∈N.primeFactors.powerset):
      |2*((E∩D.inf P).card:ℤ)-((D.inf P).card:ℤ)|≤loss D:=by
    by_cases empty:D=∅
    · subst D;simpa [loss,ZMod.card] using balance
    simpa [loss,empty] using bound D hd
  have all:=sieve_empty E N.primeFactors P loss miss fine
  have zero:(∅:Finset ℕ)∈N.primeFactors.powerset:=mem_powerset.mpr (empty_subset _)
  have part:=sum_erase_add _ loss zero
  have cut: (∑ D∈N.primeFactors.powerset.erase ∅,loss D)=
      ((N.primeFactors.powerset.erase ∅).card:ℤ)*C:=by
    rw [←nsmul_eq_mul,←sum_const];apply sum_congr rfl
    intro D h;exact if_neg (mem_erase.mp h).1
  have cc:=card_erase_add_one zero
  rw [card_powerset] at cc
  have equal:(((N.primeFactors.powerset.erase ∅).card:ℤ)+1)=(2:ℤ)^N.primeFactors.card:=by exact_mod_cast cc
  rw [cut,show loss ∅=2 from if_pos rfl] at part
  change (U.card:ℤ)≤_ at all
  rw [card,←part] at all
  have result:(N.totient:ℤ)+C≤(2:ℤ)^N.primeFactors.card*C+2:=by rw [←equal];linarith only [all]
  exact_mod_cast result

#print axioms nonunit_sieve
end Green33TotientObstruction
