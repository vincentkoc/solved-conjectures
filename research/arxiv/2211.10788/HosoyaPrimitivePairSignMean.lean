import HosoyaOddQuadraticFrobenius
import HosoyaSignedPrimeIndexRootLaw
import HosoyaPrimitiveQuadraticParity

/-! Removing both even coindices leaves exactly half of the negative-eleven signed odd law. -/
namespace Arxiv.«2211.10788».SimultaneousPrimitive
open Polynomial Finset Filter Topology OddHosoyaAction DicksonModels AlmostPrimeSupport
open Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def oddPair (p : ℕ) := ¬IsSquare (-1:ZMod p) ∧ ¬IsSquare (11:ZMod p)

theorem positive_half {G : Type*} [Fintype G] (w : G → ℝ) :
    uniform (G × ℤˣ) (fun x => if x.2=1 then w x.1 else 0)=uniform G w/2 := by
  have signs : (univ : Finset ℤˣ)={1,-1} := by ext j;simpa using Int.units_eq_one_or j
  have card : Fintype.card ℤˣ=2 := by change (univ : Finset ℤˣ).card=2;rw [signs];decide
  change (∑ x : G × ℤˣ, _)/(Fintype.card (G × ℤˣ):ℝ)=((∑ x,w x)/(Fintype.card G:ℝ))/2
  rw [Fintype.sum_prod_type,Fintype.card_prod,card,Nat.cast_mul]
  simp
  ring

theorem odd_pair_mean (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n) (h5 : 5∣n) (h11 : 11∣n)
    {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i,NeZero (d i)] (hd : ∀ i,d i∣n)
    (w : (ι × Bool → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => if oddPair p then w (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0))
      atTop (𝓝 (uniform (Motion n) (fun M => if signProduct h5 h11 M=1 then
        w (fun j => (M.reduce (hd j.1)).fixedCount j.2) else 0)/2)) := by
  let W (M : Motion n) := if signProduct h5 h11 M=1 then w (fun j => (M.reduce (hd j.1)).fixedCount j.2) else 0
  let V (p : ℕ) := w (fun j => primeRoots (model ℤ (d j.1) j.2) p)
  let P (p : ℕ) := if IsSquare (-11:ZMod p) then V p else 0
  let Q (p : ℕ) := if IsSquare (-1:ZMod p) ∧ ¬JointExclusion.quadraticObstruction p then V p else 0
  have pos := quadratic_flags_mean A odd h5 h11 d hd (fun x y => x && !y) w
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] at pos
  have eq : (fun q : Motion n × ℤˣ => if q.2=1 ∧ ¬(q.2=1 ∧ signProduct h5 h11 q.1≠1)
      then w (fun j => (q.1.reduce (hd j.1)).fixedCount j.2) else 0) =
      fun q => if q.2=1 then W q.1 else 0 := by
    funext q
    by_cases a : q.2=1 <;> by_cases b : signProduct h5 h11 q.1=1 <;> simp [W,a,b]
  rw [eq,positive_half] at pos
  have dq : Tendsto (fun X => A.avg X Q) atTop (𝓝 (uniform _ W/2)) := pos
  have dp : Tendsto (fun X => A.avg X P) atTop (𝓝 (uniform _ W)) := signed_root_mean A odd h5 h11 d hd w
  have dif := dp.sub dq
  have val : uniform _ W-uniform _ W/2=uniform _ W/2 := by ring
  rw [val] at dif
  apply CollisionLaw.mean_of_change A (b:=P-Q) 11 _ (by simpa only [map_sub] using dif)
  intro p hp prime
  let : Fact p.Prime := ⟨prime⟩
  change (if oddPair p then V p else 0)=P p-Q p
  unfold P Q oddPair JointExclusion.quadraticObstruction
  rw [minus_eleven_square (by omega : 11<p)]
  by_cases a : IsSquare (-1:ZMod p) <;> by_cases b : IsSquare (11:ZMod p) <;> simp [a,b]

#print axioms positive_half
#print axioms odd_pair_mean
end
end Arxiv.«2211.10788».SimultaneousPrimitive
