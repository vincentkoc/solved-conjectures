import Green53SparseCoordinateUniformity

/-! # Transport and fibre counts for the nonzero binary linear forms -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2
abbrev Form (n : ℕ) := Cube n →ₗ[ZMod 2] ZMod 2
abbrev Frame (n : ℕ) := Cube n ≃ₗ[ZMod 2] Cube n

open scoped Classical

noncomputable scoped instance frameFintype (n : ℕ) : Fintype (Frame n) :=
  Fintype.ofInjective (fun b : Frame n => (b : Cube n → Cube n)) DFunLike.coe_injective
noncomputable scoped instance formFintype (n : ℕ) : Fintype (Form n) :=
  Fintype.ofInjective (fun f : Form n => (f : Cube n → F)) DFunLike.coe_injective

private theorem hits_one {n : ℕ} (f : Form n) (nonzero : f ≠ 0) : ∃ x, f x = 1 := by
  by_contra! fail
  apply nonzero
  apply LinearMap.ext
  intro x
  exact (show ∀ v : F, v≠1 → v=0 from by decide) _ (fail x)

theorem binary_transporter {n : ℕ} {f g : Form n} (hf : f≠0) (hg : g≠0) :
    ∃ e : Frame n, f.comp e.toLinearMap = g := by
  obtain ⟨x,hx⟩ := hits_one f hf
  obtain ⟨y,hy⟩ := hits_one g hg
  obtain ⟨w,fw,gw⟩ : ∃ w, f w=1 ∧ g w=1 := by
    by_cases gx : g x=1
    · exact ⟨x,hx,gx⟩
    by_cases fy : f y=1
    · exact ⟨y,fy,hy⟩
    have gx0 := (show ∀ v : F, v≠1 → v=0 from by decide) _ gx
    have fy0 := (show ∀ v : F, v≠1 → v=0 from by decide) _ fy
    exact ⟨x+y,by simp [hx,fy0],by simp [hy,gx0]⟩
  have kill : (g-f) w=0 := by simp [fw,gw]
  refine ⟨LinearEquiv.transvection kill,?_⟩
  apply LinearMap.ext
  intro v
  change f (v+(g v-f v) • w)=g v
  simp [fw,smul_eq_mul]

theorem covector_orbit_bound {n : ℕ} (f y : Form n) (hf : f≠0) :
    (univ.filter fun b : Frame n => f.comp b.toLinearMap = y).card * (2^n-1) ≤ Fintype.card (Frame n) := by
  classical
  let A := univ.filter fun b : Frame n => f.comp b.toLinearMap=y
  let B := (univ : Finset (Form n)).erase 0
  have size : B.card=2^n-1 := by
    simp [B,Module.card_eq_pow_finrank (K:=F) (V:=Form n),Form,Subspace.dual_finrank_eq,
      ZMod.card,Cube]
  by_cases empty : A = ∅
  · change A.card * _ ≤ _
    simp [empty]
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
  have hy : y ≠ 0 := by
    intro zero
    apply hf
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := w.surjective x
    exact LinearMap.congr_fun ((mem_filter.mp hw).2.trans zero) z
  let s (g : Form n) : Frame n := if h : g≠0 then (binary_transporter hy h).choose else .refl _ _
  have set_s (g : Form n) (hg : g∈B) : y.comp (s g).toLinearMap = g := by
    have nz := (mem_erase.mp hg).1
    simpa [s,nz] using (binary_transporter hy nz).choose_spec
  let adjust (p : Frame n × Form n) := (s p.2).trans p.1
  have label (p : Frame n × Form n) (hp : p∈A×ˢB) :
      f.comp (adjust p).toLinearMap = p.2 := by
    obtain ⟨old,live⟩ := mem_product.mp hp
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun (mem_filter.mp old).2 (s p.2 x)).trans (LinearMap.congr_fun (set_s _ live) x)
  change A.card * _ ≤ _
  rw [←size,←card_product,←card_univ]
  apply card_le_card_of_injOn adjust (fun _ _ => mem_univ _)
  intro p hp q hq eqn
  have same : p.2=q.2 := (label p hp).symm.trans ((congrArg (fun b : Frame n => f.comp b.toLinearMap) eqn).trans (label q hq))
  refine Prod.ext ?_ same
  apply LinearEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := (s p.2).surjective x
  have eqz := LinearEquiv.congr_fun eqn z
  change p.1 (s p.2 z)=q.1 (s q.2 z) at eqz
  simpa only [←same] using eqz

end Green53BasisHoles

#print axioms Green53BasisHoles.binary_transporter
#print axioms Green53BasisHoles.covector_orbit_bound
