import MoserWormRationalGrid

/-! Finite integer vertex arrays with a decidable Euclidean step bound. -/

set_option pp.fullNames true

namespace MoserWorm.RationalTests

open MoserWorm.FiniteTests

abbrev Index (m : ℕ) := Fin (2*m^2+1)
abbrev Word (m : ℕ) := Fin (m+1) → Fin 2 → Index m

def decode {m : ℕ} (a : Index m) : ℤ := (a.val:ℤ) - (m:ℤ)^2

def vertices {m : ℕ} (a : Word m) (k : Fin (m+1)) : Lattice := fun i => decode (a k i)

def admissible (m : ℕ) (a : Word m) : Prop :=
  ∀ k : Fin m, normSq (vertices a k.succ - vertices a k.castSucc) ≤ ((m:ℤ)+4)^2

instance {m : ℕ} {a : Word m} : Decidable (admissible m a) := by
  unfold admissible
  infer_instance

def words (m : ℕ) : Finset (Word m) := Finset.univ.filter (admissible m)

noncomputable def position {m : ℕ} (a : Word m) (k : Fin (m+1)) : Plane :=
  scale m • embed (vertices a k)

noncomputable def pointCloud {m : ℕ} (a : Word m) : Finset Plane := by
  classical
  exact Finset.univ.image (position a)

noncomputable def rationalTests (m : ℕ) : Finset (Finset Plane) := by
  classical
  exact (words m).image pointCloud

theorem count (m : ℕ) : (rationalTests m).card ≤ ((2*m^2+1)^2)^(m+1) := by
  classical
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp [Word,Index]))

theorem trace_norm (f : Trace) (t : Time) : ‖f.path t‖ ≤ 1 := by
  have h := f.lip.dist_le_mul t 0
  rw [f.origin, dist_zero_right, NNReal.coe_one,one_mul] at h
  change ‖f.path t‖ ≤ |t.val-0| at h
  simpa [abs_of_nonneg t.2.1] using h.trans (by simpa [abs_of_nonneg t.2.1] using t.2.2)

theorem rounded_bounds (m : ℕ) {x : Plane} (hx : ‖x‖ ≤ 1) (i : Fin 2) :
    -(m:ℤ)^2 ≤ rounded m x i ∧ rounded m x i ≤ (m:ℤ)^2 := by
  have h := (PiLp.norm_apply_le x i).trans hx
  rw [Real.norm_eq_abs,abs_le] at h
  have hlo := mul_le_mul_of_nonneg_left h.1 (sq_nonneg (m:ℝ))
  have hhi := mul_le_mul_of_nonneg_left h.2 (sq_nonneg (m:ℝ))
  change _ ≤ ⌊_⌋ ∧ ⌊_⌋ ≤ _
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith
  · have hh : (m:ℝ)^2*x i ≤ (((m:ℤ)^2:ℤ):ℝ) := by push_cast; linarith
    simpa only [Int.floor_intCast] using Int.floor_le_floor hh

def encode {m : ℕ} (z : ℤ) (h : -(m:ℤ)^2 ≤ z ∧ z ≤ (m:ℤ)^2) : Index m :=
  ⟨(z+(m:ℤ)^2).toNat, by
    have he := Int.toNat_of_nonneg (show 0 ≤ z+(m:ℤ)^2 by linarith)
    have hv : (((z+(m:ℤ)^2).toNat:ℕ):ℤ) < ((2*m^2+1:ℕ):ℤ) := by
      rw [he]
      push_cast
      linarith
    exact_mod_cast hv⟩

theorem decode_encode {m : ℕ} (z : ℤ) (h : -(m:ℤ)^2 ≤ z ∧ z ≤ (m:ℤ)^2) :
    decode (encode z h) = z := by
  simp [decode,encode,Int.toNat_of_nonneg (show 0 ≤ z+(m:ℤ)^2 by linarith)]

noncomputable def traceWord (m : ℕ) (f : Trace) : Word m := fun k i =>
  encode (rounded m (f.path (sample m k)) i) (rounded_bounds m (trace_norm f _) i)

theorem trace_vertices (m : ℕ) (f : Trace) (k : Fin (m+1)) :
    vertices (traceWord m f) k = rounded m (f.path (sample m k)) := by
  funext i
  exact decode_encode _ _

theorem trace_mem_words {m : ℕ} (hm : 0 < m) (f : Trace) : traceWord m f ∈ words m := by
  rw [words, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun k => ?_⟩
  rw [trace_vertices,trace_vertices]
  have h := adjacent_rounding hm f k
  have hh := sq_le_sq' (by linarith [norm_nonneg (embed (rounded m (f.path (sample m k.succ)) -
    rounded m (f.path (sample m k.castSucc))))]) h
  rw [square_norm] at hh
  exact_mod_cast hh

theorem rational_near {m : ℕ} (hm : 0 < m) (f : Trace) :
    ∃ A ∈ rationalTests m, ∀ t, ∃ z ∈ A, dist (f.path t) z ≤ 7/(m:ℝ) := by
  classical
  let a := traceWord m f
  refine ⟨pointCloud a, Finset.mem_image.mpr ⟨a,trace_mem_words hm f,rfl⟩, fun t => ?_⟩
  obtain ⟨k,hk⟩ := sample_near hm t
  refine ⟨position a k, Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩, ?_⟩
  have h₁ : dist (f.path t) (f.path (sample m k)) ≤ 1/(m:ℝ) :=
    (by simpa using f.lip.dist_le_mul t (sample m k) : dist _ _ ≤ dist t (sample m k)) |>.trans hk
  have h₂ : dist (f.path (sample m k)) (position a k) ≤ 6/(m:ℝ) := by
    rw [dist_comm]
    simpa [position,a,trace_vertices] using scaled_sample hm (f.path (sample m k)) (trace_norm f _)
  exact (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end MoserWorm.RationalTests

#print axioms MoserWorm.RationalTests.count
#print axioms MoserWorm.RationalTests.rational_near
