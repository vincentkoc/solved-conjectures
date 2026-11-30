import HosoyaBilinearCorrelation
import HosoyaGoldenPhaseSums

/-! A truncated hyperbola preserves geometric cancellation between nearby, distinct columns. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset
open scoped ComplexConjugate

noncomputable def column (X : ℕ) (c : ℕ→ℂ) (z : ℂ) (m n : ℕ) :=
  if m*n≤X then c n*z^(n*m) else 0

theorem column_norm {X m n : ℕ} {z : ℂ} (hz : ‖z‖=1) (c : ℕ→ℂ) :
    ‖column X c z m n‖≤ ‖c n‖ := by
  by_cases inside : m*n≤X <;> simp [column,inside,norm_pow,hz]

private theorem pair_phase {z : ℂ} (hz : ‖z‖=1) {n k : ℕ} (h : k≤n) (m : ℕ) :
    z^(n*m)*conj (z^(k*m))=z^((n-k)*m) := by
  have cancel : z^(k*m)*conj (z^(k*m))=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hz,one_pow]
    norm_num
  rw [show n*m=(n-k)*m+k*m by rw [← Nat.add_mul,Nat.sub_add_cancel h],pow_add,mul_assoc,cancel,mul_one]

theorem pair_sum {z : ℂ} (hz : ‖z‖=1) {n k : ℕ} (lt : k<n) (X a e : ℕ) (c : ℕ→ℂ) :
    (∑ m∈Ico a e,column X c z m n*conj (column X c z m k)) =
      (c n*conj (c k))*∑ m∈Ico a (min e (X/n+1)),z^((n-k)*m) := by
  have np : 0<n := by omega
  have cut : (Ico a e).filter (fun m => m*n≤X)=Ico a (min e (X/n+1)) := by
    ext m
    simp only [mem_filter,mem_Ico,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le np]
    tauto
  rw [←cut,mul_sum,sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hin : m*n≤X
  · have kin := (Nat.mul_le_mul_left m lt.le).trans hin
    simp only [column,if_pos hin,if_pos kin,map_mul]
    rw [← pair_phase hz lt.le]
    ring
  · simp [column,hin]

theorem flip_correlation {ι : Type*} (S : Finset ι) (f g : ι→ℂ) :
    ‖∑ m∈S,f m*conj (g m)‖=‖∑ m∈S,g m*conj (f m)‖ := by
  rw [← Complex.norm_conj (∑ m∈S,f m*conj (g m)),map_sum]
  simp [mul_comm]

theorem short_block {k M : ℕ} (hk : 0<k) (hM : 0<M) (b : ℤ)
    (X a e D H : ℕ) (T : Finset ℕ) (location : T ⊆ Ico D (D+H))
    (A : ℕ→ℂ) (c : ℕ→ℂ) {U : ℝ} (weights : ∀ m∈Ico a e, ‖A m‖≤U)
    (coeff : ∀ n∈T, ‖c n‖≤1) :
    ‖∑ m∈Ico a e,A m*∑ n∈T,column X c (phase (angle k b M)) m n‖^2 ≤
      ((e-a:ℕ)*U^2)*(T.card*((e-a:ℕ)+T.card*((M:ℝ)*(3*k+M)*H))) := by
  let z := phase (angle k b M)
  let S := Ico a e
  have hz : ‖z‖=1 := phase_unit _
  have diag (n) (hn : n∈T) : ‖∑ m∈S,column X c z m n*conj (column X c z m n)‖≤S.card := by
    apply (norm_sum_le ..).trans
    have each (m) : ‖column X c z m n*conj (column X c z m n)‖≤1 := by
      rw [norm_mul,Complex.norm_conj]
      have cap := (column_norm (m:=m) (X:=X) hz c).trans (coeff n hn)
      simpa using mul_le_mul cap cap (norm_nonneg _) zero_le_one
    simpa using (sum_le_sum fun m (_ : m∈S) => each m)
  have bound (n l) (hn : n∈T) (hl : l∈T) (lt : l<n) :
      ‖∑ m∈S,column X c z m n*conj (column X c z m l)‖≤(M:ℝ)*(3*k+M)*H := by
    rw [pair_sum hz lt,norm_mul,norm_mul,Complex.norm_conj]
    have cap := mul_le_mul (coeff n hn) (coeff l hl) (norm_nonneg _) zero_le_one
    have h1 := mem_Ico.mp (location hn)
    have h2 := mem_Ico.mp (location hl)
    have gap : n-l≤H := by omega
    have paid := golden_interval hk hM (show 0<n-l by omega) b a (min e (X/n+1))
    apply (mul_le_mul_of_nonneg_right cap (norm_nonneg _)).trans
    simpa only [one_mul] using paid.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast gap) (by positivity))
  have pair (n) (hn : n∈T) (l) (hl : l∈T) (ne : n≠l) :
      ‖∑ m∈S,column X c z m n*conj (column X c z m l)‖≤(M:ℝ)*(3*k+M)*H := by
    rcases lt_or_gt_of_ne ne with h|h
    · rw [flip_correlation]
      exact bound l n hl hn h
    · exact bound n l hn hl h
  have result := bilinear_block S T A (column X c z) (by positivity) weights diag pair
  simpa only [S,Nat.card_Ico,z] using result

#print axioms pair_sum
#print axioms short_block
end Arxiv.«2211.10788».PrimeRotation
