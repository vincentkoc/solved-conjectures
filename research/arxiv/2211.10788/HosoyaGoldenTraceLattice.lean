import HosoyaGoldenUnitExponents
import Mathlib.Topology.Instances.Int

/-! Traces of a fixed golden coefficient along the unit orbit have bounded
denominator. A convergent sequence can meet that lattice only at its limit eventually. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open HosoyaRadicalClasses Filter
open scoped Topology
noncomputable section

def traceReal (z : Golden) : ℝ := realPlace z+realPlace (star z)

theorem trace_as_rat (z : Golden) : traceReal z=((QuadraticAlgebra.trace z : ℚ) : ℝ) := by
  unfold traceReal
  rw [←map_add,←QuadraticAlgebra.algebraMap_trace_eq_add_star]
  exact realPlace.commutes _

def inLattice (f : ℕ → ℝ) : Prop :=
  ∃ D : ℕ, 0<D ∧ ∀ n, ∃ y : ℤ, (D:ℝ)*f n=y

theorem trace_lattice (c : Golden) : inLattice (fun n => traceReal (c*phi^n)) := by
  let a := QuadraticAlgebra.trace c
  let b := QuadraticAlgebra.trace (c*phi)
  let D := a.den*b.den
  have ga : (a.den:ℚ)*a=a.num := by rw [mul_comm,Rat.mul_den_eq_num]
  have gb : (b.den:ℚ)*b=b.num := by rw [mul_comm,Rat.mul_den_eq_num]
  have hphi : phi^2=phi+1 := by simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
  let v := fun n : ℕ => QuadraticAlgebra.trace (c*phi^n)
  have step (n : ℕ) : v (n+2)=v (n+1)+v n := by
    have id : c*phi^(n+2)=c*phi^(n+1)+c*phi^n := by rw [pow_add,hphi,pow_succ];ring
    change QuadraticAlgebra.trace _ = _
    rw [id]
    simp [v,QuadraticAlgebra.trace] <;> ring
  have closed (n : ℕ) : ∃ y : ℤ, (D:ℚ)*v n=y := by
    induction n using Nat.twoStepInduction with
    | zero =>
      refine ⟨a.num*(b.den:ℤ),?_⟩
      have v0 : v 0=a := by simp [v,a]
      rw [v0];dsimp [D];push_cast;linear_combination (b.den:ℚ)*ga
    | one =>
      refine ⟨(a.den:ℤ)*b.num,?_⟩
      have v1 : v 1=b := by simp [v,b]
      rw [v1];dsimp [D];push_cast;linear_combination (a.den:ℚ)*gb
    | more n u w =>
      obtain ⟨y,ey⟩ := u
      obtain ⟨z,ez⟩ := w
      exact ⟨z+y,by rw [step,mul_add,ey,ez,Int.cast_add]⟩
  refine ⟨D,Nat.mul_pos a.den_pos b.den_pos,fun n => ?_⟩
  obtain ⟨y,hy⟩ := closed n
  refine ⟨y,?_⟩
  change (D:ℝ)*traceReal (c*phi^n)=(y:ℝ)
  rw [trace_as_rat]
  exact_mod_cast hy

theorem lattice_add {f g : ℕ → ℝ} (hf : inLattice f) (hg : inLattice g) :
    inLattice (fun n => f n+g n) := by
  obtain ⟨D,d,fd⟩ := hf
  obtain ⟨E,e,ge⟩ := hg
  refine ⟨D*E,Nat.mul_pos d e,fun n => ?_⟩
  obtain ⟨y,hy⟩ := fd n
  obtain ⟨z,hz⟩ := ge n
  exact ⟨(E:ℤ)*y+(D:ℤ)*z,by push_cast;linear_combination (E:ℝ)*hy+(D:ℝ)*hz⟩

theorem lattice_comp {f : ℕ → ℝ} (hf : inLattice f) (k : ℕ → ℕ) :
    inLattice (fun n => f (k n)) := by
  obtain ⟨d,h,hd⟩ := hf
  exact ⟨d,h,fun n => hd (k n)⟩

theorem integer_limit_rigid {f : ℕ → ℝ} {x : ℝ} (lim : Tendsto f atTop (𝓝 x)) :
    ∀ᶠ n : ℕ in atTop, (∃ z : ℤ, (z:ℝ)=f n) → f n=x := by
  let S := ((↑) : ℤ → ℝ) '' {z : ℤ | (z:ℝ)≠x}
  have closed : IsClosed S := Real.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete _)
  have outside : x∈Sᶜ := by rintro ⟨z,hz,eq⟩;exact hz eq
  filter_upwards [lim.eventually (closed.isOpen_compl.mem_nhds outside)] with n hn
  rintro ⟨z,hz⟩
  by_contra ne
  exact hn ⟨z,(by simpa [hz] using ne),hz⟩

#print axioms trace_lattice
#print axioms integer_limit_rigid
end
end Arxiv.«2211.10788».HosoyaMixedRank
