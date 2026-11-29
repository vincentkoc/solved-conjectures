import CunninghamPeriodicLargeSieve
import CunninghamTensorSieveEnergy

/-! A finite arithmetic large sieve for arbitrary families of squarefree products. -/

namespace CunninghamChain.CyclicSieve

open Finset

/-- A set on which every centered local factor takes its variance has size
at most the analytic large-sieve constant divided by the selected sieve mass. -/
theorem sifted_card_mul_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (cop : Pairwise (fun i j => (q i).Coprime (q j)))
    (v : (i : ι) → ZMod (q i) → ℝ) (w : ι → ℝ)
    (center : ∀ i, ∑ a, v i a = 0) (energy : ∀ i, ∑ a, (v i a)^2 = q i * w i)
    (D : Finset (Finset ι)) (Y X : ℕ) (size : ∀ T ∈ D, ∏ i ∈ T, q i ≤ Y)
    (A : Finset ℕ) (inside : A ⊆ range X)
    (safe : ∀ n ∈ A, ∀ i, v i (n:ZMod (q i)) = w i) :
    (A.card:ℝ)*(∑ T ∈ D, ∏ i ∈ T, w i) ≤
      2*((X:ℝ)+2*(Y^2:ℕ)*harmonic (Y^2)) := by
  classical
  let M := ∏ i, q i
  have mp : 0 < M := prod_pos fun i _ => NeZero.pos (q i)
  let : NeZero M := ⟨mp.ne'⟩
  let e := ZMod.prodEquivPi q cop
  let d (T : Finset ι) := ∏ i ∈ T, q i
  let f (T : Finset ι) (x : ZMod M) : ℂ := (tensor T v (e x) : ℝ)
  let F (x : ZMod M) := ∑ T ∈ D, tensor T v (e x)
  let G := ∑ T ∈ D, ∏ i ∈ T, w i
  let C := 2*((X:ℝ)+2*(Y^2:ℕ)*harmonic (Y^2))
  have per (T : Finset ι) (x : ZMod M) : f T (x+(d T:ZMod M))=f T x := by
    dsimp only [f,tensor]
    congr 1
    apply prod_congr rfl
    intro i im
    have dv := dvd_prod_of_mem q im
    have zero : (d T:ZMod (q i)) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dv
    rw [map_add,map_natCast]
    change v i (e x i + (d T:ZMod (q i))) = _
    rw [zero,add_zero]
  have samp := periodic_sampling D f d Y X
    (fun T ht => ⟨prod_pos (fun i _ => NeZero.pos (q i)),size T ht⟩) (fun T _ => per T)
  have norm (x : ZMod M) : ‖∑ T ∈ D, f T x‖^2 = (F x)^2 := by
    change ‖∑ T ∈ D, ((tensor T v (e x):ℝ):ℂ)‖^2 = _
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [norm] at samp
  have hsum : ∑ x : ZMod M, (F x)^2 = (M:ℝ)*G := by
    change (∑ x : ZMod M, (∑ T ∈ D, tensor T v (e x))^2) = _
    trans ∑ x : ((i : ι) → ZMod (q i)), (∑ T ∈ D, tensor T v x)^2
    · exact Equiv.sum_comp e.toEquiv (fun x => (∑ T ∈ D, tensor T v x)^2)
    have eq := tensor_energy v w center (fun i => by simpa only [ZMod.card] using energy i) D
    simpa only [M,G,Nat.cast_prod,ZMod.card] using eq
  rw [hsum] at samp
  have mean : ∑ n ∈ range X, (F (n:ZMod M))^2 ≤ C*G := by
    apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ (by exact_mod_cast mp)
    exact samp.trans_eq (by change C*((M:ℝ)*G) = _; ring)
  have val (n : ℕ) (hn : n∈A) : F (n:ZMod M)=G := by
    dsimp only [F,G,tensor]
    rw [map_natCast]
    exact sum_congr rfl (fun T _ => prod_congr rfl (fun i _ => safe n hn i))
  have ab : A.card*G^2 ≤ C*G := calc
    _ = ∑ _ ∈ A, G^2 := by simp
    _ = ∑ n ∈ A, (F (n:ZMod M))^2 := sum_congr rfl fun n hn => by rw [val n hn]
    _ ≤ ∑ n ∈ range X, (F (n:ZMod M))^2 := sum_le_sum_of_subset_of_nonneg inside (by intros; positivity)
    _ ≤ _ := mean
  change (A.card:ℝ)*G ≤ C
  by_cases pos : 0 < G
  · apply le_of_mul_le_mul_right (a:=G) _ pos
    simpa only [sq,mul_assoc] using ab
  · have hp : 0 ≤ (harmonic (Y^2):ℝ) := by
      have hr : 0 ≤ harmonic (Y^2) := Finset.sum_nonneg (by intros; positivity)
      exact_mod_cast hr
    have cp : 0 ≤ C := by dsimp [C]; positivity
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt pos)).trans cp

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.sifted_card_mul_mass
