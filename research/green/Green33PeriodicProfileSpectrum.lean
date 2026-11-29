import Green33PeriodicProfileCompression

/-! On supports pulled back from a cyclic quotient, summing and lifting
weights identify all feasible squared masses up to the fiber cardinality. -/
namespace Green33SupportStability
open Finset Green33SupportProfile Green33ForcedCycles Green33ForcedLift
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ+}

def squaredMasses {H : Type*} [AddCommGroup H] [Fintype H] (S : Set H) : Set ℝ :=
  {m | ∃ w : H → ℝ, (∀ x, 0 ≤ w x) ∧ (∀ x ∉ S, w x = 0) ∧
    (∀ z, 2 ≤ row w z) ∧ (∑ x, w x)^2 = m}

theorem periodic_spectrum (π : G →+ ZMod M) (P : ℕ) (pos : 0 < P)
    (fibers : ∀ z, (part π univ z).card = P) (S : Set (ZMod M)) (m : ℝ) :
    (P:ℝ)*m ∈ squaredMasses (π ⁻¹' S) ↔ m ∈ squaredMasses S := by
  let c := (Real.sqrt P)⁻¹
  have pp : (0:ℝ) < P := by exact_mod_cast pos
  have cn : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have norm : c^2*(P:ℝ) = 1 := by
    dsimp only [c]
    rw [inv_pow,Real.sq_sqrt pp.le,inv_mul_cancel₀ pp.ne']
  constructor
  · rintro ⟨w,nonneg,support,floor,total⟩
    let u := projectWeight π w
    refine ⟨fun z=>c*u z,fun z=>mul_nonneg cn (sum_nonneg (fun i _=>by
      change 0 ≤ if π i=z then w i else 0
      split <;> simp [nonneg])),?_,?_,?_⟩
    · intro z no
      have empty : u z = 0 := by
        apply sum_eq_zero
        intro i _
        change (if π i=z then w i else 0) = 0
        split_ifs with h
        · exact support i (by simpa [Set.mem_preimage,h] using no)
        · rfl
      simp [empty]
    · intro z
      rw [scale_row]
      have bound := push_floor π w 2 floor z
      rw [fibers] at bound
      calc
        2 = c^2*((P:ℝ)*2) := by rw [←mul_assoc,norm,one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left bound (sq_nonneg c)
    · rw [←mul_sum,mul_pow]
      dsimp only [u]
      rw [project_mass,total,←mul_assoc,norm,one_mul]
  · rintro ⟨w,nonneg,support,floor,total⟩
    refine ⟨fun x=>c*w (π x),fun x=>mul_nonneg cn (nonneg _),fun x no=>by
      simp [support (π x) no],?_,?_⟩
    · intro x
      rw [scale_row,pull_row π P fibers,←mul_assoc,norm,one_mul]
      exact floor _
    · rw [←mul_sum,pull_sum π P fibers,mul_pow,mul_pow,total]
      calc
        _ = (c^2*P)*((P:ℝ)*m) := by ring
        _ = _ := by rw [norm,one_mul]

theorem coset_profile_minimum (π : G →+ ZMod M) (P : ℕ) (pos : 0 < P)
    (fibers : ∀ z, (part π univ z).card = P) (a : ZMod M) (order : 3 ≤ M.val) :
    IsLeast (squaredMasses (π ⁻¹' ({a} : Set (ZMod M))ᶜ))
      ((P:ℝ)*(2*((M:ℝ)-1)^2/((M:ℝ)-2))) := by
  let S := ({a} : Set (ZMod M))ᶜ
  have base := missing_class_minimum a (by simpa only [ZMod.card] using order)
  rw [ZMod.card] at base
  have desc (m : ℝ) : m ∈ squaredMasses S ↔ ∃ w : ZMod M → ℝ,
      (∀ x,0 ≤ w x) ∧ w a=0 ∧ (∀ z,2 ≤ row w z) ∧ (∑ x,w x)^2=m := by
    simp [squaredMasses,S]
  have pp : (0:ℝ) < P := by exact_mod_cast pos
  constructor
  · exact (periodic_spectrum π P pos fibers S _).mpr ((desc _).mpr base.1)
  · intro v hv
    have eq : (P:ℝ)*(v/P)=v := mul_div_cancel₀ _ pp.ne'
    have mem := (desc _).mp ((periodic_spectrum π P pos fibers S (v/P)).mp (by rwa [eq]))
    have lower := base.2 mem
    linarith only [mul_le_mul_of_nonneg_left lower pp.le,eq]

theorem cyclic_fiber_size (M P : ℕ+) (z : ZMod M) :
    (part (reduction M P) univ z).card = P.val := by
  have onto : Function.Surjective (reduction M P) :=
    fun a=>⟨_,reduction_place a (0 : ZMod P)⟩
  rw [full_fiber _ onto]
  have h := fiber_order (reduction M P) onto
  simp only [ZMod.card] at h
  exact Nat.eq_of_mul_eq_mul_left M.property h.symm

/-- Removing the two residues above a single class at half the modulus
attains the two-hole upper bound in the ordered-pair relaxation. -/
theorem antipodal_two_hole_minimum (M : ℕ+) (a : ZMod M) (order : 3 ≤ M.val) :
    IsLeast {v : ℝ | 2*(M:ℝ)*v ∈ squaredMasses ((reduction M 2) ⁻¹' ({a} : Set (ZMod M))ᶜ)}
      (2+8/((2*(M:ℝ))*(2*M-4))) := by
  let m : ℝ := M
  have three : (3:ℝ) ≤ m := by dsimp only [m]; exact_mod_cast order
  have den : 0 < m-2 := by linarith
  have den' : 0 < 2*m-4 := by linarith
  have pos : 0 < 2*m := by linarith
  have h := coset_profile_minimum (reduction M 2) 2 (by decide) (cyclic_fiber_size M 2) a order
  change IsLeast _ ((2:ℝ)*(2*(m-1)^2/(m-2))) at h
  have eq : (2:ℝ)*(2*(m-1)^2/(m-2)) = 2*m*(2+8/((2*m)*(2*m-4))) := by
    field_simp [den.ne',den'.ne',pos.ne']
    ring
  rw [eq] at h
  exact ⟨h.1,fun v hv=>le_of_mul_le_mul_left (h.2 hv) pos⟩

#print axioms cyclic_fiber_size
#print axioms antipodal_two_hole_minimum
#print axioms periodic_spectrum
#print axioms coset_profile_minimum
end Green33SupportStability
