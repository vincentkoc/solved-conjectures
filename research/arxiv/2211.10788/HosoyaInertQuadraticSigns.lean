import HosoyaOddQuarticPositiveSigns
import HosoyaOddQuadraticFrobenius

/-! The discriminant character and quadratic survival among inert Hosoya primes. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Inert
open Polynomial Finset Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments QuarticTests
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def primeGate (p : ℕ) : Prop :=
  ¬IsSquare (5 : ZMod p) ∧ ¬JointExclusion.quadraticObstruction p

theorem five_prime (p : ℕ) [Fact p.Prime] :
    primeRoots (form ℤ .five) p=0 ↔ ¬IsSquare (5:ZMod p) := by
  rw [show primeRoots (form ℤ .five) p=0 ↔ ¬0<primeRoots (form ℤ .five) p by omega]
  apply not_congr
  change 0 < Nat.card (RootPairs.solutions (form ℤ .five) (ZMod p)) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨x,h⟩⟩,_⟩
    have hx : (form (ZMod p) .five).IsRoot x := by simpa only [←eval_map,form_map,IsRoot] using h
    exact ⟨x,by simpa only [pow_two] using ((quadratic_root 5 x).mp hx).symm⟩
  · rintro ⟨x,h⟩
    have root : (form (ZMod p) .five).IsRoot x := (quadratic_root 5 x).mpr (by simpa only [pow_two] using h.symm)
    exact ⟨⟨⟨x,by simpa only [←eval_map,form_map,IsRoot] using root⟩⟩,inferInstance⟩

variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K
variable {n : ℕ} [NeZero n] (L : Layer K n)

include L in
omit [NeZero n] in
theorem five_good :
    CollisionLaw.Good (form ℤ .five) ∧ ((form ℤ .five).map (Int.castRingHom K)).Splits := by
  refine ⟨⟨form_monic _ _,?_,?_⟩,?_⟩
  · rw [form_degree]; decide
  · rw [form_map]; exact form_separable _ _ (rational_regular _)
  · rw [form_map]
    have e : form K .five=(X-C L.disc)*(X-C (-L.disc)) := by
      change X^2-C 5=_
      rw [←L.disc_sq,map_pow,map_neg]
      ring
    rw [e]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

theorem five_fixed (h5 : 5∣n) (g : Aut K) :
    fixed K (form ℤ .five) g=0 ↔ Layer.cycloChar h5 (L.action g).slope≠1 := by
  rw [show fixed K (form ℤ .five) g=0 ↔ ¬0<fixed K (form ℤ .five) g by omega]
  apply not_congr
  rw [quad_test g .five 5 L.disc rfl L.disc_sq,L.disc_slope h5 g]
  have nz : L.disc≠0 := fun e => by have h := L.disc_sq; rw [e] at h; norm_num at h
  rw [mul_eq_right₀ nz]
  norm_cast

theorem projected_mean (h5 : 5∣n) (h11 : 11∣n) (w : Motion n → ℝ) :
    uniform (Motion n × ℤˣ) (fun q => if Layer.cycloChar h5 q.1.slope≠1 ∧
        ¬(q.2=1 ∧ signProduct h5 h11 q.1≠1) then w q.1 else 0)=
    uniform (Motion n) (fun M => (1-slopeChar h5 M)*(3-slopeChar h11 M)*w M)/8 := by
  have signs : (univ : Finset ℤˣ)={1,-1} := by
    ext j
    simpa only [mem_univ,true_iff,mem_insert,mem_singleton] using Int.units_eq_one_or j
  have row (M : Motion n) :
      (∑ s : ℤˣ, if Layer.cycloChar h5 M.slope≠1 ∧ ¬(s=1 ∧ signProduct h5 h11 M≠1) then w M else 0)=
        (1-slopeChar h5 M)*(3-slopeChar h11 M)*w M/4 := by
    rw [signs,sum_insert (by decide : (1:ℤˣ)∉({-1}:Finset ℤˣ)),sum_singleton]
    have cases' (p : ℕ) [Fact p.Prime] (h : p∣n) :
        Layer.cycloChar h M.slope=1 ∨ Layer.cycloChar h M.slope= -1 := quadraticChar_dichotomy (unitAt h M.slope).ne_zero
    rcases cases' 5 h5 with a|a <;> rcases cases' 11 h11 with b|b <;>
      simp [slopeChar,signProduct,a,b] <;> ring
  have two : Fintype.card ℤˣ=2 := by rw [←card_univ,signs]; decide
  change (∑ q : Motion n × ℤˣ, _)/(Fintype.card (Motion n × ℤˣ):ℝ)=((∑ M : Motion n, _)/(Fintype.card (Motion n):ℝ))/8
  rw [Fintype.sum_prod_type,Fintype.card_prod,two,Nat.cast_mul,Nat.cast_ofNat]
  simp_rw [row]
  rw [←sum_div]
  ring

#print axioms five_prime
#print axioms five_good
#print axioms five_fixed
#print axioms projected_mean
end
end Arxiv.«2211.10788».OddHosoyaAction.Inert
