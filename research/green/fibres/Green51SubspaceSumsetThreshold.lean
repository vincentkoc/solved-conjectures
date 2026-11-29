import Green51SumsetPatternThreshold

/-! # Exact sumsets with missing directions in a fixed subspace -/

namespace Green51FibreGraphs

open Finset
open scoped Pointwise Classical

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem image_sum_mem (e : X ≃ₗ[F] Y) (A : Finset X) (x : X) :
    e x ∈ A.image e + A.image e ↔ x ∈ A + A := by
  constructor
  · intro h
    obtain ⟨_, hp, _, hq, eq⟩ := mem_add.mp h
    obtain ⟨p, mp, rfl⟩ := mem_image.mp hp
    obtain ⟨q, mq, rfl⟩ := mem_image.mp hq
    exact mem_add.mpr ⟨p, mp, q, mq, e.injective ((map_add e _ _).trans eq)⟩
  · intro h
    obtain ⟨a, ma, b, mb, rfl⟩ := mem_add.mp h
    exact mem_add.mpr ⟨_, mem_image_of_mem e ma, _, mem_image_of_mem e mb, (map_add e _ _).symm⟩

theorem chart_patterns {m n : ℕ} (large : 2 ≤ m) (V : Submodule F X)
    (e : (Cube n × Cube m) ≃ₗ[F] X) (vertical : ∀ z, e z ∈ V ↔ z.1 = 0) :
    (∀ S : Finset X, 0 ∈ S → (Sᶜ : Set X) ⊆ V → ∃ A : Finset X, A + A = S) ↔ m + 2 ≤ n := by
  classical
  constructor
  · intro all
    apply (universal_iff _ _ large).mp
    intro R rz
    let S := univ.filter fun y : X => (e.symm y).1 ≠ 0 ∨ (e.symm y).2 ∈ R
    have zero : (0 : X) ∈ S := by simp [S, rz]
    have sub : (Sᶜ : Set X) ⊆ V := by
      intro y hy
      have out : y ∉ S := by simpa using hy
      have atzero : (e.symm y).1 = 0 := by
        by_contra ne
        exact out (mem_filter.mpr ⟨mem_univ _, Or.inl ne⟩)
      simpa using (vertical (e.symm y)).2 atzero
    obtain ⟨A, eq⟩ := all S zero sub
    refine ⟨A.image e.symm, fun w v => ?_⟩
    have h := image_sum_mem e.symm A (e (w,v))
    simpa [eq, S] using h
  · intro room S zero sub
    let R := univ.filter fun v : Cube m => e (0,v) ∈ S
    have rz : (0 : Cube m) ∈ R := by
      change (0 : Cube m) ∈ univ.filter _
      simp [show ((0,0) : Cube n × Cube m) = 0 from rfl, zero]
    obtain ⟨A, root⟩ := (universal_iff _ _ large).mpr room R rz
    refine ⟨A.image e, ?_⟩
    ext y
    obtain ⟨⟨w,v⟩, rfl⟩ := e.surjective y
    rw [image_sum_mem, root]
    by_cases ew : w = 0
    · subst w
      simp [R]
    · have keep : e (w,v) ∈ S := by
        by_contra miss
        exact ew ((vertical _).1 (sub (show e (w,v) ∈ (Sᶜ : Set X) by simpa using miss)))
      simp [ew, keep]

theorem subspace_threshold (V : Submodule F X) (large : 2 ≤ Module.finrank F V) :
    (∀ S : Finset X, 0 ∈ S → (Sᶜ : Set X) ⊆ V → ∃ A : Finset X, A + A = S) ↔
      2 * Module.finrank F V + 2 ≤ Module.finrank F X := by
  classical
  obtain ⟨U, compl⟩ := V.exists_isCompl
  let s := U.prodEquivOfIsCompl V compl.symm
  let m := Module.finrank F V
  let n := Module.finrank F U
  let u : Cube n ≃ₗ[F] U := LinearEquiv.ofFinrankEq _ _ (by simp [Cube, n])
  let v : Cube m ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ (by simp [Cube, m])
  let e : (Cube n × Cube m) ≃ₗ[F] X := (u.prodCongr v).trans s
  have vert (z : Cube n × Cube m) : e z ∈ V ↔ z.1 = 0 := by
    rw [← Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero U V compl.symm]
    change (s.symm (s ((u.prodCongr v) z))).1 = 0 ↔ z.1 = 0
    rw [s.symm_apply_apply]
    exact u.map_eq_zero_iff
  have dims : n + m = Module.finrank F X := by
    simpa only [n, m, Module.finrank_prod] using s.finrank_eq
  rw [chart_patterns large V e vert]
  change m + 2 ≤ n ↔ 2*m + 2 ≤ _
  omega


theorem odd_puncture (m : ℕ) (hm : 2 ≤ m) :
    ∃ S : Finset (Cube (2*m+1)), 0 ∈ S ∧ Sᶜ.card + 1 = 2^m ∧
      ¬ ∃ A : Finset (Cube (2*m+1)), A+A = S := by
  classical
  let e : (Cube (m+1) × Cube m) ≃ₗ[F] Cube (2*m+1) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Cube]; omega)
  let f (v : Cube m) : Cube (2*m+1) := e (0,v)
  have inj : Function.Injective f := by
    intro a b h
    exact congrArg Prod.snd (e.injective h)
  let H := (univ.erase (0 : Cube m)).image f
  have missing (w : Cube (m+1)) (v : Cube m) :
      e (w,v) ∈ H ↔ w = 0 ∧ v ≠ 0 := by
    constructor
    · intro h
      obtain ⟨u, hu, eq⟩ := mem_image.mp h
      have p : ((0,u) : Cube (m+1) × Cube m) = (w,v) := e.injective eq
      cases p
      exact ⟨rfl, (mem_erase.mp hu).1⟩
    · rintro ⟨rfl, hv⟩
      exact mem_image_of_mem f (mem_erase.mpr ⟨hv, mem_univ _⟩)
  refine ⟨Hᶜ, ?_, ?_, ?_⟩
  · rw [mem_compl]
    have h := (missing 0 0).not
    simpa [show ((0,0) : Cube (m+1) × Cube m) = 0 from rfl] using h
  · rw [compl_compl]
    change ((univ.erase (0 : Cube m)).image f).card + 1 = _
    rw [card_image_of_injective _ inj, card_erase_add_one (mem_univ _), card_univ]
    simp [Cube,Fintype.card_fun,F]
  · rintro ⟨A, root⟩
    apply smaller_impossible m hm (A.image e.symm)
    intro w v
    have mem := image_sum_mem e.symm A (e (w,v))
    simp only [e.symm_apply_apply, root, mem_compl, missing] at mem
    simpa only [mem_singleton, ne_eq, not_and_or, not_not] using mem

end Green51FibreGraphs

#print axioms Green51FibreGraphs.image_sum_mem
#print axioms Green51FibreGraphs.chart_patterns
#print axioms Green51FibreGraphs.subspace_threshold
#print axioms Green51FibreGraphs.odd_puncture
