import HosoyaSplitMotionMean
import HosoyaInertAgreementFrobenius

/-! Simultaneous finite Dickson tests in the class splitting all three quadratic fields. -/
namespace Arxiv.«2211.10788».PrimeIndexStrata
open Polynomial Finset Filter Topology DicksonModels OddHosoyaAction AlmostPrimeSupport QuarticTests
open Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def splitGate (p : ℕ) := IsSquare (5:ZMod p) ∧ IsSquare (-11:ZMod p) ∧ IsSquare (-1:ZMod p)

private theorem imaginary_prime (p : ℕ) [Fact p.Prime] :
    0<primeRoots (quadForm false) p ↔ IsSquare (-1:ZMod p) := by
  change 0 < Nat.card (Erdos478.RootPairs.solutions (quadForm false) (ZMod p)) ↔ _
  rw [Nat.card_pos_iff]
  have root (x : ZMod p) : (quadForm false).eval₂ (Int.castRingHom (ZMod p)) x=0 ↔ x^2= -1 := by
    rw [←eval_map]
    change ((form ℤ .imaginary).map _).eval x=0 ↔ _
    rw [form_map]
    exact quadratic_root _ _
  constructor
  · rintro ⟨⟨⟨x,h⟩⟩,_⟩
    exact ⟨x,by simpa only [←pow_two] using ((root x).mp h).symm⟩
  · rintro ⟨x,h⟩
    exact ⟨⟨⟨x,(root x).mpr (by simpa only [pow_two] using h.symm)⟩⟩,inferInstance⟩

private def tests : Option Bool → ℤ[X]
  | none => form ℤ .five
  | some false => minusForm ℤ
  | some true => quadForm false

variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

private theorem four_square (h4 : 4∣n) :
    (L.atDivisor (Nat.div_mul_cancel h4)).z^2= -1 := by
  let Q := L.atDivisor (Nat.div_mul_cancel h4)
  exact (sq_eq_one_iff.mp (show (Q.z^2)^2=1 by simpa only [←pow_mul] using Q.primitive.pow_eq_one)).resolve_left
    (Q.primitive.pow_ne_one_of_pos_of_lt (by decide : 2≠0) (by decide : 2<4))

private theorem split_fixed (h4 : 4∣n) (h5 : 5∣n) (h11 : 11∣n) (g : Aut K) :
    (fixed K (form ℤ .five) g≠0 ∧ 0<fixed K (minusForm ℤ) g ∧ 0<fixed K (quadForm false) g) ↔
      splitSlope h4 h5 h11 (L.action g).slope := by
  let Q := L.atDivisor (Nat.div_mul_cancel h4)
  have s5 := Inert.five_fixed L h5 g
  have fiveTest : fixed K (form ℤ .five) g≠0 ↔ Layer.cycloChar h5 (L.action g).slope=1 := by
    change (¬fixed K (form ℤ .five) g=0) ↔ _
    rw [s5];exact not_not
  have qi : 0<fixed K (quadForm false) g ↔ g Q.z=Q.z := quad_test g .imaginary (-1) Q.z rfl (four_square L h4)
  rw [fiveTest,minus_fixed L h5 h11,qi]
  by_cases five : Layer.cycloChar h5 (L.action g).slope=1
  · obtain ⟨u,ex⟩ := L.exponent g
    have sx := L.slope_fixed ex (by simpa [five] using L.disc_slope h5 g)
    have e := L.lower_exponent h4 ex
    have id : Q.phase 1=Q.z := by change Q.z^(1:ZMod 4).val=Q.z; norm_num [show (1:ZMod 4).val=1 by decide]
    have im : g Q.z=Q.z ↔ unitAt h4 (L.action g).slope=1 := by
      rw [sx]
      change g Q.z=Q.z^(unitAt h4 u).val.val at e
      rw [e]
      change Q.phase (unitAt h4 u).val=Q.z ↔ _
      rw [←id,Q.phase_injective.eq_iff]
      exact ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩
    rw [im]
    simp only [five,signProduct,one_mul,splitSlope,true_and]
    tauto
  · simp [splitSlope,five]

theorem split_observable (A : PrimeAverage) {m : ℕ} [NeZero (2*m)] (dv : 220∣2*m)
    {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i,d i∣2*m)
    (w : (ι × Bool → ℕ) → ℝ) :
    let Good := splitSlope ((by decide : 4∣220).trans dv) ((by decide : 5∣220).trans dv) ((by decide : 11∣220).trans dv)
    Tendsto (fun X => A.avg X (fun p => if splitGate p then w (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0))
      atTop (𝓝 (4*uniform (Motion (2*m)) (fun M => if Good M.slope ∧ Motion.offsetParity (dvd_mul_right 2 m) M=0
        then w (fun j => (M.reduce (hd j.1)).fixedCount j.2) else 0))) := by
  intro Good
  let K := FieldAt (2*m)
  let : NumberField K := ⟨⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let L : Layer K (2*m) := Classical.choice (layer_exists (field_splits (NeZero.pos _)))
  let h4 := (by decide : 4∣220).trans dv
  let h5 := (by decide : 5∣220).trans dv
  let h11 := (by decide : 11∣220).trans dv
  let f : Option Bool ⊕ (ι × Bool) → ℤ[X] := Sum.elim tests (fun j => model ℤ (d j.1) j.2)
  let low (i : ι) := L.atDivisor (Nat.div_mul_cancel (hd i))
  have qual (j) : CollisionLaw.Good (f j) ∧ ((f j).map (Int.castRingHom K)).Splits := by
    rcases j with (_|(_|_))|⟨t,b⟩
    · exact Inert.five_good L
    · exact minus_good L h11
    · exact quad_good L _ (four_square L h4) h11 false
    · have pos := NeZero.pos (d t)
      change CollisionLaw.Good (model ℤ (d t) b) ∧ _
      refine ⟨⟨(model_degree ℤ pos b).monic,(model_degree ℤ pos b).natDegree_eq.symm ▸ pos,?_⟩,?_⟩
      · rw [model_map];exact model_separable pos b
      · dsimp only [f,Sum.elim];rw [model_map];exact (low t).model_splits b
  let V := fun v : Option Bool ⊕ (ι × Bool) → ℕ =>
    if v (.inl none)≠0 ∧ 0<v (.inl (some false)) ∧ 0<v (.inl (some true)) then w (fun j => v (.inr j)) else 0
  let W (M : Motion (2*m)) := w (fun j => (M.reduce (hd j.1)).fixedCount j.2)
  have law := observable_mean A f K qual V
  have eq (g : Aut K) : V (fun j => fixed K (f j) g)=(if Good (L.action g).slope then W (L.action g) else 0) := by
    have eqLow (j : ι × Bool) : fixed K (model ℤ (d j.1) j.2) g=((L.action g).reduce (hd j.1)).fixedCount j.2 :=
      ((low j.1).fixed_count g j.2).trans (congrArg (fun M => M.fixedCount j.2)
        (L.action_reduce (Nat.div_mul_cancel (hd j.1)) (hd _) g))
    simp only [V,f,Sum.elim_inl,Sum.elim_inr,tests,split_fixed L h4 h5 h11,eqLow,W,Good]
  simp_rw [eq] at law
  rw [L.split_motion_mean dv W] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => V (fun j => primeRoots (f j) p)) 11 _ law
  intro p _ pr
  let : Fact p.Prime := ⟨pr⟩
  simp only [V,f,Sum.elim_inl,Sum.elim_inr,tests,ne_eq,Inert.five_prime,not_not,minus_local,imaginary_prime,splitGate]
  split <;> rename_i h <;> first | exact if_pos h | exact if_neg h

theorem split_observable_at (A : PrimeAverage) {N : ℕ} [NeZero N] (dv : 220∣N)
    {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i,d i∣N)
    (w : (ι × Bool → ℕ) → ℝ) :
    let Good := splitSlope ((by decide : 4∣220).trans dv) ((by decide : 5∣220).trans dv) ((by decide : 11∣220).trans dv)
    Tendsto (fun X => A.avg X (fun p => if splitGate p then w (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0))
      atTop (𝓝 (4*uniform (Motion N) (fun M => if Good M.slope ∧ Motion.offsetParity ((by decide : 2∣220).trans dv) M=0
        then w (fun j => (M.reduce (hd j.1)).fixedCount j.2) else 0))) := by
  obtain ⟨m,rfl⟩ := (by decide : 2∣220).trans dv
  exact split_observable A dv d hd w

#print axioms split_observable
end
end Arxiv.«2211.10788».PrimeIndexStrata
