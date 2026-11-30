import SquareRootFixedPrecision
import SquareRootEncodingWidths

/-! Clearing the product of generators handles arbitrary rational square-class
relations. The generator list is used only to prove the promise. -/
namespace PolyTime.RadicalSeparation
open BitstringEncoding

def InSquareSpan (ds : List ℕ) (n : ℕ) : Prop :=
  ∃ factors : List ℕ, factors.Sublist ds ∧ ∃ t : ℕ, n*factors.prod = t^2

theorem InSquareSpan.bounded_scaled {ds : List ℕ} {n : ℕ} (h : InSquareSpan ds n) :
    Bounded ds ((ds.prod:ℝ)*Real.sqrt n) ((ds.prod:ℝ)*Real.sqrt n) := by
  obtain ⟨f,hf,t,ht⟩ := h
  obtain ⟨k,hk⟩ := hf.prod_dvd_prod
  have prod := bounded_root_product ds f (fun d hd => hf.subset hd)
  have root : Real.sqrt n * Real.sqrt (f.prod:ℝ) = t := by
    rw [←Real.sqrt_mul (Nat.cast_nonneg _),←Nat.cast_mul,ht,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  have sq := Real.sq_sqrt (Nat.cast_nonneg f.prod : 0 ≤ (f.prod:ℝ))
  have key : (ds.prod:ℝ)*Real.sqrt n = ((k*t:ℕ):ℝ)*Real.sqrt (f.prod:ℝ) := by
    rw [hk]
    simp only [Nat.cast_mul]
    rw [←root]
    linear_combination -(k:ℝ)*Real.sqrt n*sq
  rw [key]
  exact prod.scale (k*t)

theorem scaled_sum {ds l : List ℕ} (h : ∀ n ∈ l, InSquareSpan ds n) :
    Bounded ds ((ds.prod:ℝ)*rootSum l) ((ds.prod:ℝ)*rootSum l) := by
  induction l with
  | nil => simpa [rootSum] using bounded_integer ds 0
  | cons n l ih =>
    change Bounded ds (_*(Real.sqrt n + rootSum l)) (_*(Real.sqrt n+rootSum l))
    rw [mul_add]
    exact (h n (by simp)).bounded_scaled.add (ih (fun d hd => h d (by simp [hd])))

theorem span_gap {ds a b : List ℕ} (cover : ∀ n ∈ a++b, InSquareSpan ds n)
    (positive : 0 < ds.prod) {M : ℕ} (hM : 0 < M) (mass : rootSum a + rootSum b ≤ M)
    (lt : rootSum b < rootSum a) :
    1 ≤ (rootSum a-rootSum b)*(ds.prod*(ds.prod*M)^(2^ds.length-1) : ℕ) := by
  have hD : (0:ℝ)<ds.prod := by exact_mod_cast positive
  have x := scaled_sum (fun n hn => cover n (List.mem_append_left b hn))
  have y := scaled_sum (fun n hn => cover n (List.mem_append_right a hn))
  have h := x.add y.neg
  have H : 1 ≤ (ds.prod*M : ℕ) := Nat.mul_pos positive hM
  have bound := mul_le_mul_of_nonneg_left mass hD.le
  rw [mul_add] at bound
  have strict := mul_lt_mul_of_pos_left lt hD
  have gap := (h.mono bound).gap_units (by exact_mod_cast H : (1:ℝ) ≤ ds.prod*M)
    (show (ds.prod:ℝ)*rootSum a + -((ds.prod:ℝ)*rootSum b) ≠ 0 by linarith)
  rw [abs_of_pos (by linarith)] at gap
  simp only [Nat.cast_mul,Nat.cast_pow]
  convert gap using 1
  ring

def rankPromise (k : ℕ) (a b : List ℕ) : Prop :=
  ∃ ds : List ℕ, ds.Sublist (a++b) ∧ 0 < ds.prod ∧
    (∀ n ∈ a++b, InSquareSpan ds n) ∧ 2^ds.length ≤ (inputBits a b + 1)^k

def machineScale (k : ℕ) (x : List ℕ × List ℕ) :=
  (x.1.length+x.2.length+1)*2^((inputBits x.1 x.2+1)^(k+2))

def machineTest (k : ℕ) (x : List ℕ × List ℕ) : Bool :=
  decide (lower (machineScale k x) x.1 ≤ lower (machineScale k x) x.2+x.2.length)

theorem scale_covers {D M L r k : ℕ} (hD : D ≤ 2^L) (hM : M ≤ 2^L)
    (rank : 2^r ≤ (L+1)^k) :
    D*(D*M)^(2^r-1) ≤ 2^((L+1)^(k+2)) := by
  have e : 2^r-1 ≤ (L+1)^k := by omega
  have size : D*M ≤ 2^(L+L) := by rw [pow_add];exact Nat.mul_le_mul hD hM
  calc
    _ ≤ 2^L*(2^(L+L))^(2^r-1) := Nat.mul_le_mul hD (Nat.pow_le_pow_left size _)
    _ = 2^(L+(L+L)*(2^r-1)) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have one : 1 ≤ (L+1)^k := Nat.one_le_pow _ _ (by omega)
      have mul := Nat.mul_le_mul_left (L+L) e
      have Lbound : L ≤ L^2+1 := by nlinarith [Nat.le_mul_self L]
      rw [show k+2=k+1+1 by omega,pow_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_left ((L+1)^k) Lbound,Nat.mul_le_mul_left (L^2+1) one]

theorem machine_correct (k : ℕ) (a b : List ℕ) (promise : rankPromise k a b) :
    machineTest k (a,b) = squareRootSumTwoSided a b := by
  obtain ⟨ds,sub,pos,cov,rank⟩ := promise
  let M := 1+a.sum+b.sum
  have size := scale_covers (generators_width sub) (mass_width a b) rank
  have mass : rootSum a + rootSum b ≤ M := by
    dsimp [M]
    simp only [Nat.cast_add,Nat.cast_one]
    linarith [rootSum_le_sum a,rootSum_le_sum b]
  apply compare_of_gap (fun h => span_gap cov pos (by dsimp [M];omega) mass h)
  exact Nat.mul_le_mul_left _ size

#print axioms PolyTime.RadicalSeparation.InSquareSpan.bounded_scaled
#print axioms PolyTime.RadicalSeparation.scaled_sum
#print axioms PolyTime.RadicalSeparation.span_gap
#print axioms PolyTime.RadicalSeparation.scale_covers
#print axioms PolyTime.RadicalSeparation.machine_correct
end PolyTime.RadicalSeparation
