import CunninghamJonesToricZeroFibre

/-! One critical value stays outside every positive dyadic dilation of the other branch loci. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem terminal_dilate (S : Finset K) {x : K} (mem : x∈S) (nz : x≠0) :
    ∃ v∈S, ∀ j : ℕ, 0<j → (4:K)^j*v∉S := by
  let f (i : ℕ) := (4:K)^i*x
  have inj : Function.Injective f := by
    intro i j eq
    have power : (4:K)^i=(4:K)^j := mul_right_cancel₀ nz eq
    have nat : (4:ℕ)^i=4^j := by exact_mod_cast power
    exact (pow_right_injective₀ (by decide : 0<(4:ℕ)) (by decide)) nat
  let I := f ⁻¹' (S : Set K)
  have finite : I.Finite := S.finite_toSet.preimage inj.injOn
  have start : 0∈I := by simpa [I,f] using mem
  obtain ⟨k,hk,maximal⟩ := I.exists_max_image id finite ⟨0,start⟩
  refine ⟨f k,hk,?_⟩
  intro j pos next
  have more : j+k∈I := by simpa [I,f,pow_add,mul_assoc] using next
  have le : j+k≤k := maximal _ more
  omega

def branchOffsets (p : K[X]) (b : K) : Finset K :=
  p.derivative.roots.toFinset.image (fun c => p.eval c-b)

omit [CharZero K] in
theorem mem_branchOffsets {p : K[X]} (nz : p.derivative≠0) {b v : K} :
    v∈branchOffsets p b ↔ ∃ c, p.derivative.eval c=0 ∧ p.eval c-b=v := by
  simp [branchOffsets,mem_roots nz,IsRoot]

theorem extremal_critical [IsAlgClosed K] {p : K[X]} (deg : 1<p.natDegree) {b : K}
    (regular : (p-C b).Separable) :
    ∃ c, p.derivative.eval c=0 ∧ ∀ j : ℕ, 0<j → ∀ y, p.derivative.eval y=0 →
      p.eval y-b≠(4:K)^j*(p.eval c-b) := by
  have pd : 0<p.derivative.natDegree := by rw [natDegree_derivative];omega
  have nz := ne_zero_of_natDegree_gt pd
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p.derivative (ne_of_gt (natDegree_pos_iff_degree_pos.mp pd))
  have off : p.eval x-b≠0 := by
    intro z
    have root : (p-C b).IsRoot x := by simpa [IsRoot] using z
    have dr := regular.eval₂_derivative_ne_zero (RingHom.id K) root
    exact dr (by simpa [IsRoot] using hx)
  obtain ⟨v,hv,away⟩ := terminal_dilate (branchOffsets p b)
    ((mem_branchOffsets nz).mpr ⟨x,hx,rfl⟩) off
  obtain ⟨c,hc,rfl⟩ := (mem_branchOffsets nz).mp hv
  exact ⟨c,hc,fun j hj y hy eq => away j hj ((mem_branchOffsets nz).mpr ⟨y,hy,eq⟩)⟩

#print axioms extremal_critical
#print axioms terminal_dilate
#print axioms mem_branchOffsets
end
end CunninghamChain.JonesJointFields
