import Erdos722TransportedAnisotropicForms
import Erdos722FourPointCircleIncidence

/-! A quartet with a collinear triple or an affine parallelogram contributes
no ordinary circle. A quartet entirely on a line belongs to the shared pencil. -/
namespace Erdos722.EllipsePencil
open Finset InversivePacking OvoidSections
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]
noncomputable section

theorem elliptic_edges (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) {A C : K}
    (h : A*C∈coefficients K) : A≠0 ∧ C≠0 ∧ A+C≠1 := by
  have zero : (0:K)∉coefficients K := by
    intro hit
    obtain ⟨x,hx⟩ := (coefficient_member _).mp hit
    exact no_cube_root θ sq x hx
  refine ⟨fun eq ↦ zero (by simpa [eq] using h),fun eq ↦ zero (by simpa [eq] using h),?_⟩
  intro cl
  have e : A*C=0+A^2+A := by
    rw [show C=1-A by linear_combination cl]
    ring_nf
    reduce_mod_char!
  rw [e,coefficient_shift] at h
  exact zero h

theorem normalized_rejections (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2)
    {u v : K} (n0 : (u,v)≠(0,0)) (n1 : (u,v)≠(1,0)) (n2 : (u,v)≠(0,1))
    (deg : u=0 ∨ v=0 ∨ u+v=1 ∨ (u=1 ∧ v=1)) : frameForms u v=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨A,C⟩ hit
  obtain ⟨co,eq⟩ := (framed_condition ..).mp hit
  obtain ⟨a,c,both⟩ := elliptic_edges θ sq co
  have on_axis {p z : K} (pn : p≠0) (axis : p*z^2=p*z) : z=0 ∨ z=1 := by
    have zf : z*(z-1)=0 := by
      have := mul_left_cancel₀ pn axis
      linear_combination this
    rcases mul_eq_zero.mp zf with l|r
    · exact Or.inl l
    · exact Or.inr (sub_eq_zero.mp r)
  rcases deg with rfl|rfl|line|⟨rfl,rfl⟩
  · have h : C*v^2=C*v := by simpa only [pow_two,zero_mul,mul_zero,zero_add] using eq
    rcases on_axis c h with rfl|rfl
    · exact n0 rfl
    · exact n2 rfl
  · have h : A*u^2=A*u := by simpa only [pow_two,mul_zero,add_zero] using eq
    rcases on_axis a h with rfl|rfl
    · exact n0 rfl
    · exact n1 rfl
  · have u0 : u≠0 := by rintro rfl;simp only [zero_add] at line;exact n2 (Prod.ext rfl line)
    have v0 : v≠0 := by rintro rfl;simp only [add_zero] at line;exact n1 (Prod.ext line rfl)
    have e : (A+C-1)*(u*v)=0 := by
      have ev : v=1-u := by linear_combination line
      rw [ev] at eq ⊢
      linear_combination -eq
    exact both (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_ne_zero u0 v0)))
  · rw [frame_parallelogram] at hit
    exact notMem_empty _ hit

theorem shared_line (F : Frame K) (i : Chart K) :
    ∃ B∈design (graph i),none∈B ∧ ∀ t : K,some (F.point t 0)∈B := by
  let O := F.point 0 0
  let E := F.point 1 0
  have ne : (O.1,O.2)≠(E.1,E.2) := fun e ↦ zero_ne_one (F.point_inj e).1
  let B := pointedLine O.1 O.2 E.1 E.2
  have hB : circle (graph i) B := ⟨line_card _ _ _ _ ne,_,_,_,_,line_plane _ _ _ _ _ ne⟩
  refine ⟨B,by simpa [design] using hB,(line_points ..).1,?_⟩
  intro t
  apply mem_insert_of_mem
  apply mem_image.mpr
  exact ⟨t,mem_univ _,by simp [O,E,Frame.point,mul_comm]⟩

#print axioms elliptic_edges
#print axioms normalized_rejections
#print axioms shared_line
end
end Erdos722.EllipsePencil
