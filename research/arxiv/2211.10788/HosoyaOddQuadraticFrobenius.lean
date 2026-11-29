import HosoyaOddQuadraticForms

/-! The joint prime law of the quadratic obstruction and all selected odd divisor levels. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset Filter Topology DicksonModels Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem quadratic_divisor_mean (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n)
    (h5 : 5∣n) (h11 : 11∣n) {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i,NeZero (d i)]
    (hd : ∀ i,d i∣n) (w : (ι × Bool → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => if JointExclusion.quadraticObstruction p then 0
      else w (fun j => primeRoots (model ℤ (d j.1) j.2) p))) atTop
      (𝓝 (uniform (Motion n × ℤˣ) (fun q => if q.2=1 ∧ signProduct h5 h11 q.1≠1 then 0
        else w (fun j => (q.1.reduce (hd j.1)).fixedCount j.2)))) := by
  let K := FieldAt (4*n)
  let : NumberField K := ⟨⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let Z : Layer K (4*n) := Classical.choice (layer_exists (field_splits (Nat.mul_pos (by decide : 0<4) odd.pos)))
  let L : Layer K n := Z.atDivisor (r:=4) rfl
  let i := imaginary Z
  let I := imaginarySign i (imaginary_sq Z)
  let f : Bool ⊕ (ι × Bool) → ℤ[X] := Sum.elim quadForm (fun j => model ℤ (d j.1) j.2)
  let low (t : ι) := L.atDivisor (Nat.div_mul_cancel (hd t))
  have good (j) : CollisionLaw.Good (f j) ∧ ((f j).map (Int.castRingHom K)).Splits := by
    rcases j with b|⟨t,b⟩
    · exact quad_good L i (imaginary_sq Z) h11 b
    · have pos := NeZero.pos (d t)
      change CollisionLaw.Good (model ℤ (d t) b) ∧ _
      refine ⟨⟨(model_degree ℤ pos b).monic,(model_degree ℤ pos b).natDegree_eq.symm ▸ pos,?_⟩,?_⟩
      · rw [model_map];exact model_separable pos b
      · dsimp only [f,Sum.elim]; rw [model_map]; exact (low t).model_splits b
  let V := fun v : Bool ⊕ (ι × Bool) → ℕ =>
    if 0<v (.inl false) ∧ v (.inl true)=0 then (0:ℝ) else w (fun j => v (.inr j))
  let W := fun q : Motion n × ℤˣ => if q.2=1 ∧ signProduct h5 h11 q.1≠1 then (0:ℝ)
    else w (fun j => (q.1.reduce (hd j.1)).fixedCount j.2)
  have mean := observable_mean A f K good V
  have eq (g : Aut K) : V (fun j => fixed K (f j) g)=W ((L.action.prod I) g) := by
    have lowEq (t : ι) (b : Bool) :
        fixed K (model ℤ (d t) b) g=((L.action g).reduce (hd t)).fixedCount b :=
      ((low t).fixed_count g b).trans (congrArg (fun M => M.fixedCount b)
        (L.action_reduce (Nat.div_mul_cancel (hd t)) (hd t) g))
    change (if 0<fixed K (quadForm false) g ∧ fixed K (quadForm true) g=0 then 0
      else w (fun j => fixed K (model ℤ (d j.1) j.2) g))=_
    simp only [quad_gate L i (imaginary_sq Z) h5 h11 g,lowEq]
    rfl
  simp_rw [eq] at mean
  rw [LowGapAction.quotient_mean (L.action.prod I) (independent_imaginary Z odd h5) W] at mean
  apply CollisionLaw.mean_of_change A (b:=fun p => V (fun j => primeRoots (f j) p)) 11 _ mean
  intro p hp prime
  let : Fact p.Prime := ⟨prime⟩
  have event := (QuarticTests.local_events (p:=p) (by omega)).2.1
  change decide (0<primeRoots (quadForm false) p ∧ primeRoots (quadForm true) p=0)=
    decide (JointExclusion.quadraticObstruction p) at event
  have iff := decide_eq_decide.mp event
  change (if JointExclusion.quadraticObstruction p then 0 else _)=(if 0<primeRoots (quadForm false) p ∧ primeRoots (quadForm true) p=0 then 0 else _)
  simp only [iff,f,Sum.elim_inr]

#print axioms quadratic_divisor_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
