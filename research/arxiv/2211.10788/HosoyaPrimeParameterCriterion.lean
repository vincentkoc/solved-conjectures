import HosoyaBilateralPrimeFibres
import HosoyaGaloisUnitTest
import HosoyaUnitRadical

/-! A finite set of signed target fibres, a finite Galois group and one
finite residue search per fibre decide all cofinal prime-parameter tests. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial CongruenceClosure
open scoped Classical
noncomputable section

def finiteUnitRoot (g : ℤ[X]) (m : ℕ) : Prop :=
  ∃ a : Fin m, a.val.Coprime m ∧ (m:ℤ) ∣ g.eval (a.val:ℤ)

theorem finite_unit_root_iff (g : ℤ[X]) {m : ℕ} (pos : 0 < m) :
    finiteUnitRoot g m ↔ UnitRoot g m := by
  constructor
  · rintro ⟨a,cp,dv⟩
    exact ⟨a.val,cp.isCoprime,dv⟩
  · rintro ⟨x,cx,fx⟩
    let : NeZero m := ⟨pos.ne'⟩
    let a := (x:ZMod m).val
    have cl : (a:ℤ) ≡ x [ZMOD m] := (ZMod.intCast_eq_intCast_iff ..).mp (by
      simp [a])
    refine ⟨⟨a,ZMod.val_lt _⟩,(root_class_unit cl cx).natCoprime,?_⟩
    exact Int.modEq_zero_iff_dvd.mp ((polynomial_congr g cl).trans (Int.modEq_zero_iff_dvd.mpr fx))

def finiteTest (g : ℤ[X]) : Prop :=
  0 < g.natDegree ∧ coversRoots g ∧ finiteUnitRoot g ((badModulus g)^3)

theorem UnitReduction.finite_iff {f g : ℤ[X]} (h : UnitReduction f g) :
    PrimeIntersective f ↔ finiteTest g := by
  rw [h.iff_intersective]
  by_cases pos : 0 < g.natDegree
  · have term := finite_unit_test h.monic pos h.separable h.constant_ne
    have mp := pow_pos (badModulus_pos h.separable h.constant_ne) 3
    simpa only [finiteTest,pos,true_and,finite_unit_root_iff _ mp] using term
  · have one : g=1 := h.monic.natDegree_eq_zero.mp (by omega)
    constructor
    · intro all
      obtain ⟨x,_,hit⟩ := all 2 (by decide)
      rw [one,eval_one] at hit
      exact False.elim ((by decide : ¬(2:ℤ) ∣ 1) hit)
    · exact fun t => False.elim (pos t.1)

theorem exists_reductions {P : ℤ[X]} (hm : P.Monic) (hp : 0 < P.natDegree) :
    ∃ R : ℤ → ℤ[X], ∀ w, UnitReduction (P-C w) (R w) := by
  have ex (w : ℤ) := exists_unit_reduction (hm.sub_of_left (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.mp hp)) : (P-C w).Monic)
  exact Classical.axiomOfChoice ex

theorem finite_prime_parameter_criterion {P : ℤ[X]} (R : ℤ → ℤ[X]) (r : ℕ) {d E : ℕ}
    (hd : 0 < d) (he : 0 < E) (y : ℤ) (hR : ∀ w ∈ signedFibres r d y, UnitReduction (P-C w) (R w)) :
    primeTests P r d E y ↔ ∃ w ∈ signedFibres r d y, finiteTest (R w) := by
  rw [prime_tests_iff_fibre P r hd he y]
  exact exists_congr fun w => and_congr_right fun hw => (hR w hw).finite_iff

theorem prime_tests_constant (c : ℤ) (r : ℕ) {d E : ℕ} (hd : 0 < d) (he : 0 < E) (y : ℤ) :
    primeTests (C c) r d E y ↔ signed ((r:ℤ)+d*c)=y := by
  constructor
  · intro tests
    obtain ⟨w,mem,all⟩ := (prime_tests_iff_fibre _ r hd he y).mp tests
    by_cases eq : c=w
    · exact eq ▸ (Finset.mem_filter.mp mem).2
    let M := (c-w).natAbs+1
    obtain ⟨x,_,dv⟩ := all M (by dsimp [M];omega)
    simp only [eval_sub,eval_C] at dv
    have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr eq))
      (Int.ofNat_dvd_left.mp dv)
    dsimp [M] at bound
    omega
  · intro eq M _ _ B
    obtain ⟨p,big,pr⟩ := Nat.exists_infinite_primes (B+1)
    exact ⟨p,by omega,pr,by simp [eq]⟩

#print axioms exists_reductions
#print axioms finite_prime_parameter_criterion
#print axioms prime_tests_constant
end
end Arxiv.«2211.10788».PrimeFibre
