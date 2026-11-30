import HosoyaIndexExtensionCounts
import HosoyaExtensionRootFibres

/-! Number of distinct affine roots in each finite extension, including a root lost at infinity. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open Polynomial
open scoped Polynomial Classical
noncomputable section

def extensionRootCount (p r d n : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card {x : AlgebraicClosure (ZMod p) //
    ((upperIndexPolynomial r d).map (Int.castRingHom (ZMod p))).aeval x=0 ∧ x^(p^n)=x}

private theorem chart_inverse {K : Type*} [Field K] {a b w : K} (ab : a≠b) (wn : w≠1) :
    let x := (a-w*b)/(w-1)
    x+b≠0 ∧ (x+a)/(x+b)=w := by
  let x := (a-w*b)/(w-1)
  have xeq : x+b=(a-b)/(w-1) := by dsimp [x]; field_simp; ring
  have nz : x+b≠0 := xeq ▸ div_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr wn)
  refine ⟨nz,(div_eq_iff nz).mpr ?_⟩
  dsimp [x]
  field_simp
  ring

private theorem chart_left {K : Type*} [Field K] {a b x : K} (ab : a≠b) (nz : x+b≠0) :
    let w := (x+a)/(x+b)
    (a-w*b)/(w-1)=x := by
  let w := (x+a)/(x+b)
  have wn : w≠1 := fun h => ab (add_left_cancel ((div_eq_one_iff_eq nz).mp h))
  apply (div_eq_iff (sub_ne_zero.mpr wn)).mpr
  dsimp [w]
  field_simp
  ring

theorem extension_root_count_at_pair {p r d n : ℕ} [Fact p.Prime] (hp5 : p≠5)
    {a b : AlgebraicClosure (ZMod p)} (ha : a^2=a+1) (hb : b^2=b+1)
    (hba : b=1-a) (ab : a≠b) (au : (3+a)*a^r≠0) (bu : (3+b)*b^r≠0) (hd : 0<d) (hn : 0<n) :
    let M := extensionTorusOrder p n
    let c := ((3+b)*b^r)/((3+a)*a^r)
    extensionRootCount p r d n =
      (if c^(M/M.gcd d)=1 then M.gcd d else 0) - (if c=1 then 1 else 0) := by
  let K := AlgebraicClosure (ZMod p)
  let M := extensionTorusOrder p n
  let c := ((3+b)*b^r)/((3+a)*a^r)
  let : NeZero M := ⟨(extension_order_pos Fact.out hn).ne'⟩
  let : NeZero (M : ZMod p) := ⟨(ZMod.natCast_eq_zero_iff ..).not.mpr (extension_order_coprime Fact.out hn)⟩
  let F := (upperIndexPolynomial r d).map (Int.castRingHom (ZMod p))
  let S := {x : K // F.aeval x=0 ∧ x^(p^n)=x}
  let T := {w : K // (w^M=1 ∧ w^d=c) ∧ w≠1}
  have zero (x : K) : F.aeval x=0 ↔ x+b≠0 ∧ ((x+a)/(x+b))^d=c := by
    rw [upperIndexPolynomial_aeval]; exact upperIndexForm_affine_fiber ha hb ab au hd
  let coord : S → T := fun x =>
    let z := (zero x.val).mp x.property.1
    ⟨(x.val+a)/(x.val+b),⟨(affine_extension_test hp5 ha hb hba ab au bu hd x.property.1 n).mp x.property.2,z.2⟩,
      fun hw => ab (add_left_cancel ((div_eq_one_iff_eq z.1).mp hw))⟩
  let point : T → S := fun w =>
    let x := (a-w.val*b)/(w.val-1)
    have inv := chart_inverse ab w.property.2
    have fx : F.aeval x=0 := (zero x).mpr ⟨inv.1,inv.2 ▸ w.property.1.2⟩
    ⟨x,fx,(affine_extension_test hp5 ha hb hba ab au bu hd fx n).mpr (inv.2 ▸ w.property.1.1)⟩
  let equiv : S ≃ T :=
    { toFun := coord
      invFun := point
      left_inv := fun x => Subtype.ext (chart_left ab ((zero x.val).mp x.property.1).1)
      right_inv := fun w => Subtype.ext (chart_inverse ab w.property.2).2 }
  exact (Nat.card_congr equiv).trans (punctured_unity_power_count M d c)

#print axioms extension_root_count_at_pair
end
end Arxiv.«2211.10788».IndexFactorCensus
