import Green53CovectorTransport

/-! # The probability that a uniform basis sends a given direction to a given word -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

local notation "F" => ZMod 2

private theorem detect {n : ℕ} (x : Cube n) (nx : x≠0) : ∃ f : Form n, f x=1 := by
  obtain ⟨j,hj⟩ : ∃ j, x j≠0 := by contrapose! nx; exact funext nx
  exact ⟨LinearMap.proj j,(show ∀ v : F, v≠0 → v=1 from by decide) _ hj⟩

theorem vector_transporter {n : ℕ} {x y : Cube n} (nx : x≠0) (ny : y≠0) :
    ∃ b : Frame n, b x=y := by
  obtain ⟨f,fx⟩ := detect x nx
  obtain ⟨g,gy⟩ := detect y ny
  obtain ⟨L,lx,ly⟩ : ∃ L : Form n, L x=1 ∧ L y=1 := by
    by_cases fy : f y=1
    · exact ⟨f,fx,fy⟩
    by_cases gx : g x=1
    · exact ⟨g,gx,gy⟩
    have fy0 := (show ∀ v : F, v≠1 → v=0 from by decide) _ fy
    have gx0 := (show ∀ v : F, v≠1 → v=0 from by decide) _ gx
    exact ⟨f+g,by simp [fx,gx0],by simp [fy0,gy]⟩
  have kill : L (y-x)=0 := by simp [lx,ly]
  exact ⟨LinearEquiv.transvection kill,by change x+L x • (y-x)=y; simp [lx]⟩

theorem vector_trial_bound {n : ℕ} (x y : Cube n) (nx : x≠0) :
    (univ.filter fun b : Frame n => b x=y).card * (2^n-1) ≤ Fintype.card (Frame n) := by
  classical
  let A := univ.filter fun b : Frame n => b x=y
  let B := (univ : Finset (Cube n)).erase 0
  have size : B.card=2^n-1 := by simp [B,Cube,ZMod.card]
  by_cases empty : A=∅
  · change A.card*_ ≤ _
    simp [empty]
  obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr empty
  have ny : y≠0 := fun zero => nx (b.map_eq_zero_iff.mp ((mem_filter.mp hb).2.trans zero))
  let e (z : Cube n) := if nz : z≠0 then (vector_transporter ny nz).choose else LinearEquiv.refl F (Cube n)
  have last (z : Cube n) (hz : z∈B) : e z y=z := by
    have nz := (mem_erase.mp hz).1
    simpa [e,nz] using (vector_transporter ny nz).choose_spec
  let adjust (p : Frame n × Cube n) := p.1.trans (e p.2)
  have read (p : Frame n × Cube n) (hp : p∈A×ˢB) : adjust p x=p.2 := by
    obtain ⟨old,live⟩ := mem_product.mp hp
    change e p.2 (p.1 x)=p.2
    rw [(mem_filter.mp old).2,last _ live]
  change A.card*_ ≤ _
  rw [←size,←card_product,←card_univ]
  apply card_le_card_of_injOn adjust (fun _ _ => mem_univ _)
  intro p hp q hq eqn
  have same : p.2=q.2 := (read p hp).symm.trans ((LinearEquiv.congr_fun eqn x).trans (read q hq))
  refine Prod.ext ?_ same
  apply LinearEquiv.ext
  intro v
  apply (e p.2).injective
  have h := LinearEquiv.congr_fun eqn v
  change e p.2 (p.1 v)=e q.2 (q.1 v) at h
  simpa only [←same] using h

end Green53PairedComplements

#print axioms Green53PairedComplements.vector_transporter
#print axioms Green53PairedComplements.vector_trial_bound
