import HosoyaGoldenBlockDiscrepancy
import HosoyaMarkedGoldenGrids

/-! Counting intervals on marked golden rotations over complete and incomplete rational blocks. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset Real

noncomputable def orbitSum (u v x : ℝ) (N : ℕ) : ℝ :=
  ((∑ i∈range N,floorInterval u v (x*i):ℤ):ℝ)

theorem orbit_sum_add (u v x : ℝ) (N K : ℕ) :
    orbitSum u v x (N+K)=orbitSum u v x N+orbitSum (u+x*N) (v+x*N) x K := by
  unfold orbitSum
  rw [sum_range_add,Int.cast_add]
  congr 1
  apply congrArg (fun a : ℤ => (a:ℝ))
  apply sum_congr rfl
  intro j _
  simp [floorInterval,Nat.cast_add,mul_add,add_assoc]

theorem orbit_sum_nonnegative {u v : ℝ} (uv : u≤v) (x : ℝ) (N : ℕ) : 0≤orbitSum u v x N := by
  unfold orbitSum
  exact_mod_cast (sum_nonneg (s:=range N) (fun j _ => sub_nonneg.mpr
    (Int.floor_mono (add_le_add uv (le_refl (x*j))))) : 0≤∑ j∈range N,floorInterval u v (x*j))

theorem grid_prefix_discrepancy {u v x : ℝ} (uv : u≤v) (r : ℚ)
    (close : ∀ i : ℕ,i≤r.den → |x*i-(r:ℝ)*i| ≤1/(r.den:ℝ)) (N : ℕ) :
    |orbitSum u v x N-N*(v-u)| ≤3*(N/r.den:ℕ)+(r.den:ℝ)*(v-u)+3 := by
  let q := r.den
  have full (a b : ℝ) : |orbitSum a b x q-q*(b-a)| ≤3 := full_block_discrepancy r close a b
  have runs (m : ℕ) (a b : ℝ) :
      |orbitSum a b x (m*q)-((m*q:ℕ):ℝ)*(b-a)| ≤3*m := by
    induction m generalizing a b with
    | zero => simp [orbitSum]
    | succ m ih =>
      rw [Nat.succ_mul,orbit_sum_add,Nat.cast_add]
      let t : ℝ := x*(m*q:ℕ)
      have F := full (a+t) (b+t)
      rw [show b+t-(a+t)=b-a by ring] at F
      have split : orbitSum a b x (m*q)+orbitSum (a+t) (b+t) x q-
          (((m*q:ℕ):ℝ)+q)*(b-a)=(orbitSum a b x (m*q)-((m*q:ℕ):ℝ)*(b-a))+
          (orbitSum (a+t) (b+t) x q-q*(b-a)) := by ring
      rw [split]
      exact (abs_add_le ..).trans (by rw [Nat.cast_succ];linarith only [ih a b,F])
  have tail {s : ℕ} (sq : s≤q) {a b : ℝ} (ab : a≤b) :
      |orbitSum a b x s-s*(b-a)| ≤q*(b-a)+3 := by
    have part : orbitSum a b x s≤orbitSum a b x q := by
      have h := orbit_sum_add a b x s (q-s)
      rw [Nat.add_sub_of_le sq] at h
      linarith only [h,orbit_sum_nonnegative (add_le_add ab (le_refl (x*s))) x (q-s)]
    have degree := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr sq) (sub_nonneg.mpr ab)
    have non := orbit_sum_nonnegative ab x s
    have f := (abs_le.mp (full a b)).2
    apply abs_le.mpr
    constructor <;> nlinarith only [part,degree,non,f,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sub_nonneg.mpr ab)]
  let m := N/q
  let s := N%q
  have id : m*q+s=N := Nat.div_add_mod' N q
  let t : ℝ := x*(m*q:ℕ)
  have rt := tail (Nat.mod_lt N r.pos).le (add_le_add uv (le_refl t))
  rw [show v+t-(u+t)=v-u by ring] at rt
  have split : orbitSum u v x N-(N:ℝ)*(v-u)=
      (orbitSum u v x (m*q)-((m*q:ℕ):ℝ)*(v-u))+
      (orbitSum (u+t) (v+t) x s-(s:ℝ)*(v-u)) := by
    nth_rw 1 [←id]
    rw [orbit_sum_add]
    have cast : ((m*q:ℕ):ℝ)+(s:ℝ)=N := by exact_mod_cast id
    dsimp only [t]
    linarith only [congrArg (fun z : ℝ => z*(v-u)) cast]
  rw [split]
  exact (abs_add_le ..).trans (by linarith only [runs m u v,rt])

theorem marked_prefix_discrepancy {D Q : ℕ} (dp : 0<D) (qp : 0<Q) {u v : ℝ} (uv : u≤v) (N : ℕ) :
    |orbitSum u v (goldenRatio*D) N-N*(v-u)| ≤
      3*((3*(D:ℝ)+1)*N/(Q+1))+(Q:ℝ)*(v-u)+3 := by
  obtain ⟨r,size,lower,close⟩ := marked_golden_grid dp qp
  have raw := grid_prefix_discrepancy uv r close N
  have den : ((N/r.den:ℕ):ℝ)≤(3*(D:ℝ)+1)*N/(Q+1) := by
    apply (le_div_iff₀ (by positivity : 0<(Q:ℝ)+1)).mpr
    exact_mod_cast (calc
      (N/r.den)*(Q+1) ≤ (N/r.den)*((3*D+1)*r.den) := Nat.mul_le_mul_left _ lower
      _ = (3*D+1)*((N/r.den)*r.den) := by ring
      _ ≤ (3*D+1)*N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  linarith only [raw,den,mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr size) (sub_nonneg.mpr uv)]

#print axioms grid_prefix_discrepancy
#print axioms marked_prefix_discrepancy
end Arxiv.«2211.10788».PrimeRotation
