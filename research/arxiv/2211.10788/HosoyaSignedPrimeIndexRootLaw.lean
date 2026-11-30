import HosoyaNegativeElevenSplitting
import HosoyaOddDivisorRootLaw

/-! Joint ordinary-prime observables for the quadratic character and odd root counts. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Polynomial Finset Filter Topology OddHosoyaAction DicksonModels Erdos478 Erdos478.RootMoments Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem signed_root_mean (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n)
    (h5 : 5∣n) (h11 : 11∣n) {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i,NeZero (d i)]
    (hd : ∀ i,d i∣n) (w : (ι × Bool → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => if IsSquare (-11:ZMod p) then
      w (fun i => primeRoots (model ℤ (d i.1) i.2) p) else 0)) atTop
      (𝓝 (uniform (Motion n) (fun M => if signProduct h5 h11 M=1 then
        w (fun i => (M.reduce (hd i.1)).fixedCount i.2) else 0))) := by
  let K := FieldAt n
  let : NumberField K := ⟨⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance,to_normal := SplittingField.instNormal _ }
  let L : Layer K n := Classical.choice (layer_exists (field_splits odd.pos))
  let form : Unit ⊕ (ι × Bool) → ℤ[X] := Sum.elim (fun _ => minusForm ℤ) (fun i => model ℤ (d i.1) i.2)
  let obs := fun x : (Unit ⊕ (ι × Bool)) → ℕ => if 0<x (.inl ()) then w (fun i => x (.inr i)) else 0
  let W := fun M : Motion n => if signProduct h5 h11 M=1 then w (fun i => (M.reduce (hd i.1)).fixedCount i.2) else 0
  have good (j) : CollisionLaw.Good (form j) ∧ ((form j).map (Int.castRingHom K)).Splits := by
    rcases j with j|⟨i,b⟩
    · exact minus_good L h11
    · have pos : 0<d i := Nat.pos_of_dvd_of_pos (hd i) odd.pos
      change CollisionLaw.Good (model ℤ (d i) b) ∧ _
      refine ⟨⟨(model_degree ℤ pos b).monic,(model_degree ℤ pos b).natDegree_eq.symm ▸ pos,?_⟩,?_⟩
      · rw [model_map];exact model_separable pos b
      · change ((model ℤ (d i) b).map _).Splits
        rw [model_map];exact (L.atDivisor (Nat.div_mul_cancel (hd i))).model_splits b
  have law := observable_mean A form K good obs
  have obsEq (g : Aut K) : obs (fun j => fixed K (form j) g)=W (L.action g) := by
    have low (j : ι × Bool) : fixed K (model ℤ (d j.1) j.2) g=((L.action g).reduce (hd j.1)).fixedCount j.2 :=
      ((L.atDivisor (Nat.div_mul_cancel (hd j.1))).fixed_count g j.2).trans
        (congrArg (fun M => M.fixedCount j.2) (L.action_reduce (Nat.div_mul_cancel (hd j.1)) (hd _) g))
    simp only [obs,W,form,Sum.elim_inl,Sum.elim_inr,minus_fixed L h5 h11 g,low]
  simp_rw [obsEq] at law
  rw [LowGapAction.quotient_mean L.action (L.action_surjective odd) W] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => obs (fun j => primeRoots (form j) p)) 11 _ law
  intro p _ pr
  let : Fact p.Prime := ⟨pr⟩
  by_cases h : IsSquare (-11:ZMod p) <;> simp only [obs,form,Sum.elim_inl,Sum.elim_inr,minus_local,h,if_true,if_false]

#print axioms signed_root_mean
end
end Arxiv.«2211.10788».AlmostPrimeSupport
