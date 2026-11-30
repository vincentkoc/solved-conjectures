import Green51MarkedFlatWindow
import Green51SumsetFlatReadout
import Green51LinearVacancyErrors

/-! # Count bounds for the largest flat in the Bernoulli self-sumset -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow Filter
open scoped Classical Topology

theorem dimension_bounds (d t : ℕ) {r : ℕ} (hr : 0< r) (room : r≤ d)
    (space : t≤⌊slope r*((d-r:ℕ):ℝ)⌋₊) {q : ℝ} (lo : 0≤ q) (hi : q≤1) :
    let T := (univ : Finset (Cube d)).erase 0
    let m := (T.card:ℝ)*q
    let e := (m*(1-q)+m^2)/(2:ℝ)^d
    prob q T (fun D => D.card< lowerIndex (d-r) r t)-lowerLoss r t-e≤ prob q T (avoidsFlat r) ∧
    prob q T (avoidsFlat r)≤ prob q T (fun D => D.card< upperIndex (d-r) r t)+upperLoss r t+e := by
  obtain ⟨n,eq⟩ : ∃ n,n+r=d := ⟨d-r,Nat.sub_add_cancel room⟩
  subst d
  simp only [show n+r-r=n by omega] at space ⊢
  exact marked_bounds n t hr space lo hi

noncomputable def transferError (n : ℕ) (p : ℝ) :=
  (hole_mean n p*(1-vacancy n p)+(hole_mean n p)^2)/(2:ℝ)^(n+2)+32*Real.sqrt (budget n p)

theorem finite_window (n t : ℕ) {r : ℕ} (hr : 0< r) (room : r< n+2)
    (space : t≤⌊slope r*((n+2-r:ℕ):ℝ)⌋₊) (p : Set.Icc (0:ℝ) 1)
    (live : 1≤ hole_mean n p) (tiny : budget n p≤1/1024) :
    below (vacancy n p) n (lowerIndex (n+2-r) r t)-lowerLoss r t-transferError n p≤ readout n r p ∧
    readout n r p≤ below (vacancy n p) n (upperIndex (n+2-r) r t)+upperLoss r t+transferError n p := by
  let q := mark n p
  let L := hole_mean n p
  let e := (L*(1-(q:ℝ))+L^2)/(2:ℝ)^(n+2)
  have b := dimension_bounds (n+2) t hr room.le space q.2.1 q.2.2
  change below (vacancy n p) n _-lowerLoss r t-e≤ prob (vacancy n p) (sites n) (avoidsFlat r) ∧
    prob (vacancy n p) (sites n) (avoidsFlat r)≤ below (vacancy n p) n _+upperLoss r t+e at b
  have h := abs_le.mp (readout_error room p.2.1 p.2.2 live tiny)
  change _- (e+32*Real.sqrt (budget n p))≤_ ∧ _≤_+(e+32*Real.sqrt (budget n p))
  constructor <;> linarith [b.1,b.2,h.1,h.2]

theorem transfer_decay (p : ℕ → Set.Icc (0:ℝ) 1) {C : ℝ} (hc : 0≤ C)
    (cap : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)≤ C*dimension n) :
    Tendsto (fun n => transferError n (p n)) atTop (𝓝 0) := by
  obtain ⟨_,_,e,b⟩ := linear_mark_budget p hc cap
  have s := (Real.continuous_sqrt.continuousAt.tendsto.comp b).const_mul (32:ℝ)
  simpa only [Real.sqrt_zero,mul_zero,add_zero,transferError,Green51GaussianPlaneWindow.mark,Function.comp_def] using e.add s

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.dimension_bounds
#print axioms Green51FixedCodimensionFlats.finite_window
#print axioms Green51FixedCodimensionFlats.transfer_decay
