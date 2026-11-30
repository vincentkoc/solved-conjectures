import CunninghamJonesKummerDecomposition

/-! In positive dyadic degree only the two linear binary residues occur above two. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Algebra NumberField Ideal UniqueFactorizationMonoid
open scoped NumberField Polynomial Classical
noncomputable section

def dyadicPrimeType (K : Type*) [Field K] [NumberField K] (h : ℕ) : Prop :=
  ∃ P Q : primesOver (span {(2:ℤ)}) (𝓞 K), P≠Q ∧
    (∀ R, R=P ∨ R=Q) ∧
    (P.val.inertiaDeg ℤ=1 ∧ P.val.ramificationIdx ℤ=1) ∧
    (Q.val.inertiaDeg ℤ=1 ∧ Q.val.ramificationIdx ℤ=2^h-1)

theorem dyadic_degree_prime_type {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (gen : pb.gen=(θ:K)) (a : ℕ) {h : ℕ} (hh : 0<h)
    (minimal : minpoly ℤ θ=jonesSumPolynomial (4*a+2) (2^h)) : dyadicPrimeType K h := by
  have model : minpoly ℤ θ=jonesSumPolynomial (4*a+2) (2^h*1) := by simpa using minimal
  obtain ⟨E,stat⟩ := jones_primes_above_two pb θ gen a h 1 (by decide) model
  let L : Binary := X-1
  have im : L.Monic := by simpa [L] using monic_X_sub_C (1:ZMod 2)
  have ir : Irreducible L := by simpa [L] using irreducible_X_sub_C (1:ZMod 2)
  have ne : (X:Binary)≠L := by
    intro he
    have := congrArg (Polynomial.eval (0:ZMod 2)) he
    simp [L] at this
  have ys : normalizedFactors (X^(1:ℕ)-1:Binary)={L} := by
    simp only [pow_one,normalizedFactors_irreducible ir,im.normalize_eq_self,L]
  have support : RingOfIntegers.monicFactorsMod θ 2={X,L} := by
    unfold RingOfIntegers.monicFactorsMod
    rw [model,←finite_map_int PadicInt.toZMod,finite_binary_support a h 1 (by decide),ys]
    simp [hh.ne']
  let A : RingOfIntegers.monicFactorsMod θ 2 := ⟨X,by rw [support];simp⟩
  let B : RingOfIntegers.monicFactorsMod θ 2 := ⟨L,by rw [support];simp⟩
  refine ⟨E.symm A,E.symm B,fun eq => ne (congrArg Subtype.val (E.symm.injective eq)),?_,?_,?_⟩
  · intro R
    have mem : (E R).val∈({X,L}:Finset Binary) := (congrArg (fun S : Finset Binary => (E R).val∈S) support).mp (E R).property
    rw [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with u|v
    · exact Or.inl ((E.symm_apply_eq).mpr (Subtype.ext u.symm)).symm
    · exact Or.inr ((E.symm_apply_eq).mpr (Subtype.ext v.symm)).symm
  · obtain ⟨f,e⟩ := stat A
    change (E.symm A).val.inertiaDeg ℤ=1 ∧ (E.symm A).val.ramificationIdx ℤ=1
    exact ⟨by simpa [A] using f,by
      change (E.symm A).val.ramificationIdx ℤ+(if (X:Binary)=L then 1 else 0)=_ at e
      rw [ys] at e
      simpa [A,ne] using e⟩
  · obtain ⟨f,e⟩ := stat B
    change (E.symm B).val.inertiaDeg ℤ=1 ∧ (E.symm B).val.ramificationIdx ℤ=2^h-1
    have degL : L.natDegree=1 := by simpa [L] using natDegree_X_sub_C (1:ZMod 2)
    refine ⟨f.trans degL,?_⟩
    change _ + (if L=X-1 then 1 else 0)=(if L=X then 1 else 0)+2^h*(if L∈normalizedFactors (X^1-1:Binary) then 1 else 0) at e
    rw [if_pos (show L=X-1 from rfl)] at e
    have plus : (E.symm B).val.ramificationIdx ℤ+1=2^h := by simpa only [ys,if_pos (show L=X-1 from rfl),if_neg ne.symm,
      Multiset.mem_singleton_self,if_true,mul_one,zero_add] using e
    omega

#print axioms dyadic_degree_prime_type
end
end CunninghamChain.JonesFactorCounting
