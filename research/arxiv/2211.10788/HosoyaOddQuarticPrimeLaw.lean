import HosoyaOddQuarticExtra
import HosoyaOddQuarticPositiveSigns

/-! A prime-root law for the additional quartic exclusion with arbitrary odd divisor observables. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset Filter Topology DicksonModels Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments QuarticTests
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def label (j : Bool × Bool) : QuarticTests.Test :=
  if j.1 then (if j.2 then .targetQuartic else .sourceQuartic)
  else (if j.2 then .eleven else .imaginary)

private def localExtra (x : Bool × Bool → ℕ) : Bool :=
  !(decide (0<x (false,false) ∧ x (false,true)=0)) && decide (0<x (true,false) ∧ x (true,true)=0)

def extraObstruction (p : ℕ) : Prop :=
  ¬JointExclusion.quadraticObstruction p ∧ quarticObstruction p

theorem extra_divisor_mean (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n)
    (h5 : 5∣n) (h11 : 11∣n) {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i,NeZero (d i)]
    (hd : ∀ i,d i∣n) (w : (ι × Bool → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => if extraObstruction p then
      w (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0)) atTop
      (𝓝 (uniform (Motion n) (fun M => (1+slopeChar h5 M)*(1+slopeChar h11 M)*
        w (fun j => (M.reduce (hd j.1)).fixedCount j.2))/32)) := by
  let K := FieldAt (4*n)
  let : NumberField K := ⟨⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let Z : Layer K (4*n) := Classical.choice (layer_exists (field_splits (Nat.mul_pos (by decide : 0<4) odd.pos)))
  let L := Z.atDivisor (r:=4) rfl
  let T : Layer K 4 := Z.atDivisor (r:=n) (Nat.mul_comm n 4)
  obtain ⟨r,ri,ru,rv⟩ := compatible_radicals Z h11
  let I := imaginarySign r.i r.hi
  let W (M : Motion n) := w (fun j => (M.reduce (hd j.1)).fixedCount j.2)
  let f : (Bool × Bool) ⊕ (ι × Bool) → ℤ[X] := Sum.elim (fun j => form ℤ (label j)) (fun j => model ℤ (d j.1) j.2)
  let V := fun v : (Bool × Bool) ⊕ (ι × Bool) → ℕ => if localExtra (fun j => v (.inl j))
    then w (fun j => v (.inr j)) else 0
  have good (j) : CollisionLaw.Good (f j) ∧ ((f j).map (Int.castRingHom K)).Splits := by
    rcases j with ⟨t,b⟩|⟨i,b⟩
    · cases t
      · exact quad_good L r.i r.hi h11 b
      · let k : QuarticTests.Test := if b then .targetQuartic else .sourceQuartic
        change CollisionLaw.Good (form ℤ k) ∧ _
        refine ⟨⟨form_monic _ _,?_,?_⟩,?_⟩
        · rw [form_degree]; cases b <;> decide
        · rw [form_map]; exact form_separable _ _ (rational_regular k)
        · change ((form ℤ k).map _).Splits
          rw [form_map]
          exact (model_four (K:=K) b) ▸ T.model_splits b
    · have pos := NeZero.pos (d i)
      change CollisionLaw.Good (model ℤ (d i) b) ∧ _
      refine ⟨⟨(model_degree ℤ pos b).monic,(model_degree ℤ pos b).natDegree_eq.symm ▸ pos,?_⟩,?_⟩
      · rw [model_map];exact model_separable pos b
      · dsimp only [f,Sum.elim];rw [model_map];exact (L.atDivisor (Nat.div_mul_cancel (hd i))).model_splits b
  have law := observable_mean A f K good V
  have eq (g : Aut K) : V (fun j => fixed K (f j) g)=
      if extraEvent (fun t => fixed K (form ℤ t) g) then W (L.action g) else 0 := by
    have low (j : ι × Bool) : fixed K (f (.inr j)) g=((L.action g).reduce (hd j.1)).fixedCount j.2 :=
      ((L.atDivisor (Nat.div_mul_cancel (hd j.1))).fixed_count g j.2).trans
        (congrArg (fun M => M.fixedCount j.2) (L.action_reduce (Nat.div_mul_cancel (hd j.1)) (hd j.1) g))
    dsimp only [V]
    simp_rw [low]
    rfl
  simp_rw [eq] at law
  rw [extra_mean r L.action (r.kernel_flips Z odd h5 h11 ri ru rv) W] at law
  let gate := fun q : Motion n × ℤˣ => if q.2=1 ∧ Layer.cycloChar h5 q.1.slope=1 ∧
    Layer.cycloChar h11 q.1.slope=1 then W q.1 else 0
  have e (g : Aut K) : (if r.bits g 0 && r.bits g 1 && r.bits g 2 then W (L.action g) else 0)=
      gate ((L.action.prod I) g) := by
    simp only [all_fixed_gate L r h5 h11 ru (by simpa only [ri] using rv)]
    rfl
  have onto : Function.Surjective (L.action.prod I) := by
    have ee : I=imaginarySign (imaginary Z) (imaginary_sq Z) := by
      ext g
      simp only [I,imaginarySign_apply,ri]
    rw [ee]
    exact independent_imaginary Z odd h5
  simp_rw [e] at law
  rw [LowGapAction.quotient_mean (L.action.prod I) onto gate,positive_sign_mean h5 h11 W] at law
  have coeff (x : ℝ) : x/8/4=x/32 := by ring
  rw [coeff] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => V (fun j => primeRoots (f j) p)) 11 _ law
  intro p hp prime
  let : Fact p.Prime := ⟨prime⟩
  have events := (local_events (p:=p) (by omega)).2
  have local_eq : localExtra (fun j => primeRoots (f (.inl j)) p)=decide (extraObstruction p) := by
    change extraEvent (primeCounts p)=_
    rw [extraEvent,events.1,events.2]
    by_cases q : JointExclusion.quadraticObstruction p <;> by_cases k : quarticObstruction p <;> simp [extraObstruction,q,k]
  simp only [V,local_eq,decide_eq_true_eq, f,Sum.elim_inr]

#print axioms extra_divisor_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
