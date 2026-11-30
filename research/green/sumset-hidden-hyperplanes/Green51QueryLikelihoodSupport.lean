import Green51HiddenNormalFamily

/-! # Exact variation as the unsupported fraction of ambient tuples -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles
open scoped Classical

theorem vote_fibre {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (hp : 0< h) (a : Fin h → Cube d) :
    (votes (fun s : ↥(avoiding D) => s.val) a).card = (univ.filter (fun f : normalSpace D w => row D w a f=signal)).card := by
  let e := formEquiv D hw
  let W := normalSpace D w
  let B := univ.filter (fun f : W => row D w a f=signal)
  let H := votes (fun s : ↥(avoiding D) => s.val) a
  have nz (f : W) (mem : f∈B) : f≠0 := by
    intro z
    subst f
    have g := congrFun (congrFun (mem_filter.mp mem).2 ⟨0,hp⟩) 0
    exact (zero_ne_one : (0:ZMod 2)≠1) g
  let toH (f : ↥B) : ↥H := ⟨e ⟨f.val,nz _ f.property⟩,
    (row_fibre D hw _ a).mpr (mem_filter.mp f.property).2⟩
  have onto : Function.Surjective toH := by
    intro s
    let v := e.symm s.val
    have hv : e v∈H := (e.apply_symm_apply s.val).symm ▸ s.property
    have b : v.val∈B := mem_filter.mpr ⟨mem_univ _,(row_fibre D hw v a).mp hv⟩
    exact ⟨⟨v.val,b⟩,Subtype.ext (e.apply_symm_apply s.val)⟩
  have inj : Function.Injective toH := by
    intro a b eqn
    have q := e.injective (congrArg Subtype.val eqn)
    exact Subtype.ext (congrArg (fun v : Active D w => v.val) q)
  have count := Fintype.card_congr (Equiv.ofBijective toH ⟨inj,onto⟩)
  simpa only [Fintype.card_coe,H,B] using count.symm

theorem fibre_budget {G M : Type*} [AddGroup G] [AddCommGroup M] [Fintype G] [Fintype M] [DecidableEq M]
    (f : G →+ M) {y : M} (hy : y∈Set.range f) :
    Fintype.card G≤ Fintype.card M*(univ.filter (fun x : G => f x=y)).card := by
  have term (z : M) : (univ.filter (fun x : G => f x=z)).card≤(univ.filter (fun x : G => f x=y)).card := by
    by_cases h : z∈Set.range f
    · exact (AddMonoidHom.card_fiber_eq_of_mem_range f h hy).le
    · have e : univ.filter (fun x : G => f x=z)=∅ := filter_false_of_mem (fun x _ hz => h ⟨x,hz⟩)
      simp [e]
  have count := sum_card_fiberwise_eq_card_filter (univ : Finset G) (univ : Finset M) f
  simp only [mem_univ,filter_true,card_univ] at count
  calc
    Fintype.card G = _ := count.symm
    _ ≤ ∑ _ : M,(univ.filter (fun x : G => f x=y)).card := sum_le_sum (fun z _ => term z)
    _ = _ := by simp

theorem support_density {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (hp : 0< h) (a : Fin h → Cube d)
    (nz : likelihood (fun s : ↥(avoiding D) => s.val) a≠0) :
    1≤ likelihood (fun s : ↥(avoiding D) => s.val) a := by
  let H := votes (fun s : ↥(avoiding D) => s.val) a
  have pos : 0< H.card := Nat.pos_of_ne_zero (fun e => nz (by simp [likelihood,show (votes _ a).card=0 from e]))
  have eq := vote_fibre D hw hp a
  change H.card=_ at eq
  obtain ⟨f,mem⟩ := card_pos.mp (eq ▸ pos)
  have hy : signal∈Set.range (row D w a).toAddMonoidHom := ⟨f,(mem_filter.mp mem).2⟩
  have b := fibre_budget (G:=normalSpace D w) (M:=Fin h → Cube 1) (y:=signal) (row D w a).toAddMonoidHom hy
  change Fintype.card (normalSpace D w) ≤ Fintype.card (Fin h → Cube 1)*(univ.filter (fun x : normalSpace D w => row D w a x=signal)).card at b
  rw [←admissible_count D hw,←eq] at b
  have target : Fintype.card (Fin h → Cube 1)=2^h := by simp [Cube,Fintype.card_fun,ZMod.card]
  rw [target] at b
  have ap : 0<(avoiding D).card := by
    obtain ⟨s,_⟩ := card_pos.mp pos
    exact card_pos.mpr ⟨s.val,s.property⟩
  unfold likelihood
  rw [Fintype.card_coe]
  apply (one_le_div (by exact_mod_cast ap)).mpr
  exact_mod_cast (Nat.le_of_succ_le b)

theorem variation_exact {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (hp : 0< h)
    (mass : ∑ a : Fin h → Cube d,likelihood (fun s : ↥(avoiding D) => s.val) a=Fintype.card (Fin h → Cube d)) :
    variation (fun a : Fin h → Cube d => likelihood (fun s : ↥(avoiding D) => s.val) a)=
      unsupported (fun a : Fin h → Cube d => likelihood (fun s : ↥(avoiding D) => s.val) a) :=
  support_exact _ mass (support_density D hw hp)

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.vote_fibre
#print axioms Green51HiddenFlatSampling.fibre_budget
#print axioms Green51HiddenFlatSampling.support_density
#print axioms Green51HiddenFlatSampling.variation_exact
