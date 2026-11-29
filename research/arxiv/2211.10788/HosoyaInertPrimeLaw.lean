import HosoyaInertQuadraticSigns

/-! Joint Frobenius law for inert quadratic survival and arbitrary odd Dickson levels. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Inert
open Polynomial Finset Filter Topology DicksonModels Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments QuarticTests
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def baseForm : Option Bool → ℤ[X]
  | none => form ℤ .five
  | some b => quadForm b

theorem divisor_mean (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n)
    (h5 : 5∣n) (h11 : 11∣n) {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i,NeZero (d i)]
    (hd : ∀ i,d i∣n) (w : (ι × Bool → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => if primeGate p then
      w (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0)) atTop
      (𝓝 (uniform (Motion n) (fun M => (1-slopeChar h5 M)*(3-slopeChar h11 M)*
        w (fun j => (M.reduce (hd j.1)).fixedCount j.2))/8)) := by
  let K := FieldAt (4*n)
  let : NumberField K := ⟨⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let Z : Layer K (4*n) := Classical.choice (layer_exists (field_splits (Nat.mul_pos (by decide : 0<4) odd.pos)))
  let L : Layer K n := Z.atDivisor (r:=4) rfl
  let i := imaginary Z
  let I := imaginarySign i (imaginary_sq Z)
  let f : Option Bool ⊕ (ι × Bool) → ℤ[X] := Sum.elim baseForm (fun j => model ℤ (d j.1) j.2)
  let low (t : ι) := L.atDivisor (Nat.div_mul_cancel (hd t))
  have good (j) : CollisionLaw.Good (f j) ∧ ((f j).map (Int.castRingHom K)).Splits := by
    rcases j with (_|b)|⟨t,b⟩
    · exact five_good L
    · exact quad_good L i (imaginary_sq Z) h11 b
    · have pos := NeZero.pos (d t)
      change CollisionLaw.Good (model ℤ (d t) b) ∧ _
      refine ⟨⟨(model_degree ℤ pos b).monic,(model_degree ℤ pos b).natDegree_eq.symm ▸ pos,?_⟩,?_⟩
      · rw [model_map]; exact model_separable pos b
      · dsimp only [f,Sum.elim]; rw [model_map]; exact (low t).model_splits b
  let V := fun v : Option Bool ⊕ (ι × Bool) → ℕ =>
    if v (.inl none)=0 ∧ ¬(0<v (.inl (some false)) ∧ v (.inl (some true))=0)
    then w (fun j => v (.inr j)) else 0
  let W := fun M : Motion n => w (fun j => (M.reduce (hd j.1)).fixedCount j.2)
  let F := fun q : Motion n × ℤˣ => if Layer.cycloChar h5 q.1.slope≠1 ∧ ¬(q.2=1 ∧ signProduct h5 h11 q.1≠1)
    then W q.1 else 0
  have law := observable_mean A f K good V
  have eq (g : Aut K) : V (fun j => fixed K (f j) g)=F ((L.action.prod I) g) := by
    have lowEq (t : ι) (b : Bool) : fixed K (model ℤ (d t) b) g=((L.action g).reduce (hd t)).fixedCount b :=
      ((low t).fixed_count g b).trans (congrArg (fun M => M.fixedCount b)
        (L.action_reduce (Nat.div_mul_cancel (hd t)) (hd t) g))
    change (if fixed K (form ℤ .five) g=0 ∧ ¬(0<fixed K (quadForm false) g ∧ fixed K (quadForm true) g=0)
      then w (fun j => fixed K (model ℤ (d j.1) j.2) g) else 0)=_
    simp only [five_fixed L h5 g,quad_gate L i (imaginary_sq Z) h5 h11 g,lowEq]
    rfl
  simp_rw [eq] at law
  rw [LowGapAction.quotient_mean (L.action.prod I) (independent_imaginary Z odd h5) F,projected_mean h5 h11 W] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => V (fun j => primeRoots (f j) p)) 11 _ law
  intro p hp pr
  let : Fact p.Prime := ⟨pr⟩
  have event := (local_events (p:=p) (by omega)).2.1
  change decide (0<primeRoots (quadForm false) p ∧ primeRoots (quadForm true) p=0)=
    decide (JointExclusion.quadraticObstruction p) at event
  change (if primeGate p then _ else 0)=(if primeRoots (form ℤ .five) p=0 ∧
    ¬(0<primeRoots (quadForm false) p ∧ primeRoots (quadForm true) p=0) then _ else 0)
  by_cases gate : ¬IsSquare (5:ZMod p) ∧ ¬JointExclusion.quadraticObstruction p <;>
    simp only [primeGate,five_prime p,decide_eq_decide.mp event,gate,if_false,f,Sum.elim_inr]

#print axioms divisor_mean
end
end Arxiv.«2211.10788».OddHosoyaAction.Inert
