import Green42ToeplitzRootWindows
import Green42DiagonalAverages

/-! A finite Toeplitz section gives an inequality with explicit boundary weights. -/

open Finset Matrix
open Green42ToeplitzRootWindows Green42DiagonalAverages Green42WindowRootMixtures
open Green42IntervalRootDeficit Green42WindowCorrelationSums
open scoped InnerProductSpace MatrixOrder

namespace Green42FiniteToeplitzCertificate

def matrix (a : ℕ → ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ := fun i j => a (Nat.dist i.val j.val)

theorem gram (a : ℕ → ℝ) (N L : ℕ) (off : ∀ i, N ≤ i → a i=0) (hp : (matrix a L).PosSemidef) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin L),
      (∀ i j, i+N ≤ j → ⟪v i,v j⟫_ℝ=0) ∧
      ∀ i<L, ∀ j<L, ⟪v i,v j⟫_ℝ=a (Nat.dist i j) := by
  obtain ⟨B,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  let col (i : Fin L) : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 fun t => B t i
  have eq (i j : Fin L) : ⟪col i,col j⟫_ℝ=a (Nat.dist i.val j.val) := by
    have h' := congrArg (fun A : Matrix (Fin L) (Fin L) ℝ => A i j) h
    simpa [col,PiLp.inner_apply,matrix,Matrix.mul_apply,Matrix.star_eq_conjTranspose,mul_comm] using h'.symm
  let v (i : ℕ) := if hi : i<L then col ⟨i,hi⟩ else 0
  have agree (i : ℕ) (hi : i<L) (j : ℕ) (hj : j<L) : ⟪v i,v j⟫_ℝ=a (Nat.dist i j) := by
    simpa [v,hi,hj] using eq ⟨i,hi⟩ ⟨j,hj⟩
  refine ⟨v,?_,agree⟩
  intro i j hj
  by_cases ha : i<L <;> by_cases hb : j<L
  · rw [agree i ha j hb,Nat.dist_eq_sub_of_le (by omega),off _ (by omega)]
  all_goals simp [v,ha,hb]

theorem unscaled (a : ℕ → ℝ) (ha : a 0=1) (N L j : ℕ) (hN : 0<N)
    (off : ∀ i, N ≤ i → a i=0) (hp : (matrix a L).PosSemidef) :
    let m := square a L/N
    0 ≤ m ∧ m ≤ L ∧
      |((L-j:ℕ):ℝ)*a j-((N-j:ℕ):ℝ)/N*L| ≤ Real.sqrt (m*(L-m))/2+2*(L-m) := by
  obtain ⟨v,band,hv⟩ := gram a N L off hp
  obtain ⟨x,diag,m⟩ := read_all v N L band
  have diag' (s : ℕ) : (∑ p ∈ range L,lag N s (x p) (x p))=((L-s:ℕ):ℝ)*a s := by
    rw [diag]
    calc _ = ∑ _i ∈ range (L-s),a s := by
             apply sum_congr rfl
             intro i hi
             have q := mem_range.mp hi
             rw [hv i (by omega) (i+s) (by omega),Nat.dist_eq_sub_of_le (by omega),Nat.add_sub_cancel_left]
         _ = _ := by simp
  have en : (∑ p ∈ range L,energy N (x p))=(L:ℝ) := by
    simpa [lag,energy,ha,pow_two] using diag' 0
  have mm : (∑ p ∈ range L,mass N (x p))=square a L/N := by
    rw [show (∑ p ∈ range L,mass N (x p))=(∑ p ∈ range L,(total N (x p))^2)/N by rw [sum_div]; rfl,m]
    congr 1
    apply sum_congr rfl
    intro i hi
    exact sum_congr rfl fun j hj => hv i (mem_range.mp hi) j (mem_range.mp hj)
  have h := mixture N j hN (range L) x
  dsimp only at h ⊢
  rwa [en,mm,diag'] at h

theorem normalize {M L C t : ℝ} (hL : 0<L) (hM : 0 ≤ M) (hML : M ≤ L)
    (h : |C-t*L| ≤ Real.sqrt (M*(L-M))/2+2*(L-M)) :
    let q := M/L
    0 ≤ q ∧ q ≤ 1 ∧ |C/L-t| ≤ Real.sqrt (q*(1-q))/2+2*(1-q) := by
  let q := M/L
  have hm : M=L*q := by dsimp [q]; field_simp
  have ha : 0 ≤ q := div_nonneg hM hL.le
  have hb : q ≤ 1 := (div_le_one hL).2 hML
  refine ⟨ha,hb,?_⟩
  change |C/L-t| ≤ Real.sqrt (q*(1-q))/2+2*(1-q)
  have rad : M*(L-M)=L^2*(q*(1-q)) := by rw [hm]; ring
  rw [rad,Real.sqrt_mul (sq_nonneg L),Real.sqrt_sq hL.le] at h
  have prod : |C/L-t| * L = |C-t*L| := by
    calc _ = |C/L-t| * |L| := by rw [abs_of_pos hL]
         _ = |(C/L-t)*L| := (abs_mul ..).symm
         _ = _ := by congr 1; field_simp
  apply (mul_le_mul_iff_of_pos_right hL).mp
  rw [prod]
  nlinarith [h]

end Green42FiniteToeplitzCertificate
