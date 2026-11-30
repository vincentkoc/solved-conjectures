import HosoyaCoindexSourceFieldHeight
import HosoyaCoindexReducedCoordinates
import HosoyaCoindexPrimeFibreMass
import Erdos478LocalFrobeniusLift

/-! Different affine motions of a pair of roots give different prime ideals at full source primes. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open Polynomial NumberField Ideal OddHosoyaAction Finset Erdos478.FrobeniusCounts Erdos478.LocalWitness
open scoped NumberField
noncomputable section

private theorem same_integer_residue {A F : Type*} [CommRing A] [Field F]
    (f g : A →+* F) (eq : RingHom.ker f=RingHom.ker g) {z : A} {k : ℕ} (h : f z=k) : g z=k := by
  have mem : z-k∈RingHom.ker f := by rw [RingHom.mem_ker,map_sub,map_natCast,h,sub_self]
  rw [eq,RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero] at mem
  exact mem

private theorem prime_kernel {A F : Type*} [CommRing A] [Field F] {p : ℕ} [Fact p.Prime]
    (f : A →+* F) (ι : ZMod p →+* F) : (RingHom.ker f).LiesOver (span {(p:ℤ)}) := by
  constructor
  rw [Ideal.under,RingHom.comap_ker,←ZMod.ker_intCastRingHom]
  have eq : f.comp (algebraMap ℤ A) = ι.comp (Int.castRingHom (ZMod p)) := Subsingleton.elim _ _
  rw [eq,RingHom.ker_comp_of_injective _ ι.injective]

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)

private def coordinateInt (i : ZMod n) : 𝓞 (sourcePair L) :=
  ⟨sourceCoordinate L i,source_root_integral (NeZero.pos n) (source_coordinate_equation L i)⟩

theorem many_source_ideals (odd : Odd n) {p : ℕ} [hp : Fact p.Prime]
    (full : Nat.card {x : ZMod p // DicksonDivisors.D n x= -3}=n) :
    n*Nat.totient n ≤ (above (sourcePair L) p).card := by
  classical
  let b := span {(p:ℤ)}
  let : b.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have nz : b≠⊥ := by simp [b,hp.out.ne_zero]
  obtain ⟨J,jm,comp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=𝓞 K) b
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))];exact bot_le)
  let : J.IsMaximal := jm
  let : J.LiesOver b := ⟨comp.symm⟩
  let F:=(𝓞 K) ⧸ J
  let : Field F := Ideal.Quotient.field J
  let ρ := Ideal.Quotient.mk J
  let ι := residueEmbedding J (p:=p)
  obtain ⟨inj,rational⟩:=residue_coordinates L ρ ι full
  let I := (ZMod n)ˣ × ZMod n
  let motion (u : I) : Motion n := ⟨u.1,u.2,0⟩
  choose σ hσ using fun u => L.action_surjective odd (motion u)
  let f (u : I) := ρ.comp (RingOfIntegers.mapRingHom ((σ u).toRingHom.comp (sourcePair L).val.toRingHom))
  have eval (u : I) (i : ZMod n) : f u (coordinateInt L i)=ρ (integralNode L (u.2+u.1.val*i)) := by
    apply congrArg ρ
    apply Subtype.ext
    change (σ u) (L.node false i)=L.node false (u.2+u.1.val*i)
    rw [L.action_spec,hσ]
    rfl
  have mem (u : I) : RingHom.ker (f u)∈above (sourcePair L) p := by
    apply (IsDedekindDomain.mem_primesOverFinset_iff nz _).mpr
    exact ⟨RingHom.ker_isPrime _,prime_kernel _ ι⟩
  let code (u : I) : ↥(above (sourcePair L) p) := ⟨RingHom.ker (f u),mem u⟩
  have unique : Function.Injective code := by
    intro u v same
    have eq : RingHom.ker (f u)=RingHom.ker (f v) := congrArg Subtype.val same
    have move (i : ZMod n) : u.2+u.1.val*i=v.2+v.1.val*i := by
      apply inj
      change ρ (integralNode L (u.2+u.1.val*i))=ρ (integralNode L (v.2+v.1.val*i))
      rw [←eval u i,←eval v i]
      obtain ⟨r,hr⟩ := rational (u.2+u.1.val*i)
      have h : f u (coordinateInt L i)=r.val := by
        rw [eval,hr,←map_natCast ι,ZMod.natCast_zmod_val]
      exact h.trans (same_integer_residue _ _ eq h).symm
    have t : u.2=v.2 := by simpa using move 0
    exact Prod.ext (Units.ext (by simpa [t] using move 1)) t
  have count := Fintype.card_le_of_injective code unique
  simpa [I,Fintype.card_prod,ZMod.card_units_eq_totient,ZMod.card,Nat.mul_comm] using count

theorem source_prime_fibre (odd : Odd n) {p : ℕ} [Fact p.Prime]
    (full : Nat.card {x : ZMod p // DicksonDivisors.D n x= -3}=n) :
    (above (sourcePair L) p).card=n*Nat.totient n ∧
    ∀ P∈above (sourcePair L) p,P.absNorm=p := by
  have many := many_source_ideals L odd full
  rw [←source_pair_degree L odd] at many ⊢
  exact full_prime_fibre many

#print axioms source_prime_fibre
end
end Arxiv.«2211.10788».CoindexDiscriminants
