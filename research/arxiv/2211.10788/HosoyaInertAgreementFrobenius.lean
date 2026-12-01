import HosoyaInertPrimeLaw
import HosoyaPrimitivePairSignMean

/-! The fifth and eleventh slope signs determine the inert equal-parity stratum; the imaginary sign can be fixed independently. -/
namespace Arxiv.«2211.10788».PrimeIndexStrata
open Polynomial Finset Filter Topology DicksonModels OddHosoyaAction AlmostPrimeSupport QuarticTests SimultaneousPrimitive
open Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def inertGate (half : Bool) (p : ℕ) := ¬IsSquare (5:ZMod p) ∧ IsSquare (-11:ZMod p) ∧ (half=true → IsSquare (-1:ZMod p))

private theorem imaginary_local (p : ℕ) [Fact p.Prime] :
    0<primeRoots (quadForm false) p ↔ IsSquare (-1:ZMod p) := by
  change 0 < Nat.card (Erdos478.RootPairs.solutions (quadForm false) (ZMod p)) ↔ _
  rw [Nat.card_pos_iff]
  have test (x : ZMod p) : (quadForm false).eval₂ (Int.castRingHom (ZMod p)) x=0 ↔ x^2= -1 := by
    rw [←eval_map]
    change ((QuarticTests.form ℤ .imaginary).map _).eval x=0 ↔ _
    rw [QuarticTests.form_map]
    exact QuarticTests.quadratic_root _ _
  constructor
  · rintro ⟨⟨⟨x,h⟩⟩,_⟩
    exact ⟨x,by simpa only [←pow_two] using ((test x).mp h).symm⟩
  · rintro ⟨x,h⟩
    exact ⟨⟨⟨x,(test x).mpr (by simpa only [pow_two] using h.symm)⟩⟩,inferInstance⟩

private def signForm : Option Bool → ℤ[X]
  | none => form ℤ .five
  | some false => minusForm ℤ
  | some true => quadForm false

theorem inert_observable (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n)
    (h5 : 5∣n) (h11 : 11∣n) {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i,NeZero (d i)]
    (hd : ∀ i,d i∣n) (half : Bool) (w : (ι × Bool → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => if inertGate half p then
      w (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0)) atTop
      (𝓝 (uniform (Motion n × ℤˣ) (fun q => if Layer.cycloChar h5 q.1.slope≠1 ∧
        signProduct h5 h11 q.1=1 ∧ (half=true → q.2=1)
        then w (fun j => (q.1.reduce (hd j.1)).fixedCount j.2) else 0))) := by
  let K := FieldAt (4*n)
  let : NumberField K := ⟨⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let Z : Layer K (4*n) := Classical.choice (layer_exists (field_splits (Nat.mul_pos (by decide : 0<4) odd.pos)))
  let L : Layer K n := Z.atDivisor (r:=4) rfl
  let i := imaginary Z
  let I := imaginarySign i (imaginary_sq Z)
  let f : Option Bool ⊕ (ι × Bool) → ℤ[X] := Sum.elim signForm (fun j => model ℤ (d j.1) j.2)
  let low (t : ι) := L.atDivisor (Nat.div_mul_cancel (hd t))
  have good (j) : CollisionLaw.Good (f j) ∧ ((f j).map (Int.castRingHom K)).Splits := by
    rcases j with (_|(_|_))|⟨t,b⟩
    · exact Inert.five_good L
    · exact minus_good L h11
    · exact quad_good L i (imaginary_sq Z) h11 false
    · have pos : 0<d t := Nat.pos_of_dvd_of_pos (hd t) odd.pos
      change CollisionLaw.Good (model ℤ (d t) b) ∧ _
      refine ⟨⟨(model_degree ℤ pos b).monic,(model_degree ℤ pos b).natDegree_eq.symm ▸ pos,?_⟩,?_⟩
      · rw [model_map];exact model_separable pos b
      · dsimp only [f,Sum.elim];rw [model_map];exact (low t).model_splits b
  let V := fun v : Option Bool ⊕ (ι × Bool) → ℕ =>
    if v (.inl none)=0 ∧ 0<v (.inl (some false)) ∧ (half=true → 0<v (.inl (some true)))
    then w (fun j => v (.inr j)) else 0
  let W := fun q : Motion n × ℤˣ => if Layer.cycloChar h5 q.1.slope≠1 ∧ signProduct h5 h11 q.1=1 ∧ (half=true → q.2=1)
    then w (fun j => (q.1.reduce (hd j.1)).fixedCount j.2) else 0
  have law := observable_mean A f K good V
  have eq (g : Aut K) : V (fun j => fixed K (f j) g)=W ((L.action.prod I) g) := by
    have lowEq (j : ι × Bool) : fixed K (model ℤ (d j.1) j.2) g=((L.action g).reduce (hd j.1)).fixedCount j.2 :=
      ((low j.1).fixed_count g j.2).trans (congrArg (fun M => M.fixedCount j.2)
        (L.action_reduce (Nat.div_mul_cancel (hd j.1)) (hd _) g))
    have im : 0<fixed K (quadForm false) g ↔ I g=1 := by
      rw [show 0<fixed K (quadForm false) g ↔ g i=i from quad_test g .imaginary _ i rfl (imaginary_sq Z)]
      change (g i=i) ↔ (if g i=i then (1:ℤˣ) else -1)=1
      split <;> simp_all
    simp only [V,W,f,Sum.elim_inl,Sum.elim_inr,signForm,Inert.five_fixed L h5 g,minus_fixed L h5 h11 g,im,lowEq,MonoidHom.prod_apply]
  simp_rw [eq] at law
  rw [LowGapAction.quotient_mean (L.action.prod I) (independent_imaginary Z odd h5) W] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => V (fun j => primeRoots (f j) p)) 11 _ law
  intro p hp pr
  let : Fact p.Prime := ⟨pr⟩
  simp only [V,f,Sum.elim_inl,Sum.elim_inr,signForm,Inert.five_prime,minus_local,imaginary_local,inertGate]
  split <;> rename_i h <;> first | exact if_pos h | exact if_neg h | exact (if_pos h).symm | exact (if_neg h).symm

theorem inert_projection {n : ℕ} [NeZero n] (h5 : 5∣n) (h11 : 11∣n) (half : Bool) (w : Motion n → ℝ) :
    uniform (Motion n × ℤˣ) (fun q => if Layer.cycloChar h5 q.1.slope≠1 ∧
      signProduct h5 h11 q.1=1 ∧ (half=true → q.2=1) then w q.1 else 0)=
    uniform (Motion n) (fun M => (1-slopeChar h5 M)*(1-slopeChar h11 M)*w M)/(if half then 8 else 4) := by
  have signs : (univ : Finset ℤˣ)={1,-1} := by ext j;simpa using Int.units_eq_one_or j
  have two : Fintype.card ℤˣ=2 := by change (univ : Finset ℤˣ).card=2;rw [signs];decide
  let c : ℝ := if half then 4 else 2
  have row (M : Motion n) :
      (∑ s : ℤˣ, if Layer.cycloChar h5 M.slope≠1 ∧ signProduct h5 h11 M=1 ∧ (half=true → s=1)
        then w M else 0)=(1-slopeChar h5 M)*(1-slopeChar h11 M)*w M/c := by
    rw [signs,sum_insert (by decide : (1:ℤˣ)∉({-1}:Finset ℤˣ)),sum_singleton]
    have cases' (p : ℕ) [Fact p.Prime] (h : p∣n) :
        Layer.cycloChar h M.slope=1 ∨ Layer.cycloChar h M.slope= -1 := quadraticChar_dichotomy (unitAt h M.slope).ne_zero
    rcases cases' 5 h5 with a|a <;> rcases cases' 11 h11 with b|b <;> cases half <;>
      simp [c,slopeChar,signProduct,a,b] <;> ring
  change (∑ q : Motion n × ℤˣ, _)/(Fintype.card (Motion n × ℤˣ):ℝ)=((∑ M : Motion n, _)/(Fintype.card (Motion n):ℝ))/_
  rw [Fintype.sum_prod_type,Fintype.card_prod,two,Nat.cast_mul,Nat.cast_ofNat]
  simp_rw [row]
  rw [←sum_div]
  cases half <;> simp [c] <;> ring

#print axioms inert_observable
#print axioms inert_projection
end
end Arxiv.«2211.10788».PrimeIndexStrata
