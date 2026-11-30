import Green55RankPenaltyAttainment

/-! # Moving the rank-limited test to the standard coordinate space -/

open Finset Green55SplitPhaseCharacters Green55SplitPhaseCorrelation Green55BilinearRankPenalty
  Green55RankTruncationBlocks
open scoped ComplexConjugate

namespace Green55BilinearRankTransport

variable {p : ℕ} [Fact p.Prime]

abbrev Bil (G : Type*) [AddCommGroup G] [Module (ZMod p) G] := G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p

section
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Module (ZMod p) G] [Module (ZMod p) H]

def transport (e : G ≃ₗ[ZMod p] H) (T : Bil (p := p) G) : Bil (p := p) H :=
  (e.arrowCongr (e.arrowCongr (LinearEquiv.refl _ _))) T

theorem rank_transport (e : G ≃ₗ[ZMod p] H) (T : Bil (p := p) G) :
    Module.finrank (ZMod p) (transport e T).range = Module.finrank (ZMod p) T.range := by
  let d : (G →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p) := e.arrowCongr (LinearEquiv.refl (ZMod p) (ZMod p))
  change Module.finrank (ZMod p) (d.toLinearMap.comp (T.comp e.symm.toLinearMap)).range = _
  rw [LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top T
    (LinearMap.range_eq_top.mpr e.symm.surjective)]
  exact d.finrank_map_eq _

theorem untransport (e : G ≃ₗ[ZMod p] H) (T : Bil (p := p) H) :
    transport e (transport e.symm T) = T := by
  ext x y
  change T (e (e.symm x)) (e (e.symm y)) = T x y
  simp

end

noncomputable def witness (p m : ℕ) [Fact p.Prime] (q : V p (m+m) × V p (m+m)) : ℂ :=
  phase (blocks p m m q.1) (blocks p m m q.2)

noncomputable def testValue {n : ℕ} (f : V p n × V p n → ℂ) (T : Bil (p := p) (V p n))
    (a b c : V p n → ℂ) : ℂ :=
  (1 / (p^(2*n) : ℝ)) * ∑ x, ∑ y, f (x,y) * star (a x*b y*c (x-y)*ZMod.stdAddChar (T x y))

theorem transported_value {m : ℕ} (T : Bil (p := p) (V p (m+m))) (a b c : V p (m+m) → ℂ) :
    testValue (witness p m) T a b c =
      let e := blocks p m m
      correlation (transport e T) (a ∘ e.symm) (b ∘ e.symm) (c ∘ e.symm) := by
  classical
  let e := blocks p m m
  let f (x y : Space p m) := phase x y * conj ((a ∘ e.symm) x * (b ∘ e.symm) y *
    (c ∘ e.symm) (x-y) * ZMod.stdAddChar (transport e T x y))
  have step (x y : V p (m+m)) : witness p m (x,y) * star (a x*b y*c (x-y)*ZMod.stdAddChar (T x y)) =
      f (e x) (e y) := by
    change phase (e x) (e y) * conj _ = phase (e x) (e y) *
      conj (a (e.symm (e x)) * b (e.symm (e y)) * c (e.symm (e x-e y)) *
        ZMod.stdAddChar (T (e.symm (e x)) (e.symm (e y))))
    simp
  have den : (p:ℂ)^(2*(m+m)) = (Fintype.card (V p m) : ℂ)^4 := by
    simp only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
    rw [← pow_mul]
    congr 1
    omega
  unfold testValue
  simp_rw [step]
  have inner (x : V p (m+m)) : (∑ y, f (e x) (e y)) = ∑ y, f (e x) y := e.toEquiv.sum_comp _
  simp_rw [inner]
  have outer : (∑ x, ∑ y, f (e x) y) = ∑ x, ∑ y, f x y := e.toEquiv.sum_comp (fun x => ∑ y, f x y)
  rw [outer]
  change _ = (∑ x, ∑ y, f x y) / _
  push_cast
  rw [den]
  ring

end Green55BilinearRankTransport

#print axioms Green55BilinearRankTransport.rank_transport
#print axioms Green55BilinearRankTransport.untransport
#print axioms Green55BilinearRankTransport.transported_value
