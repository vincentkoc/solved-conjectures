import Green51ManyLocalLabels

/-! # Single and multiple target differences inside one coset -/

open scoped Pointwise

open Finset
namespace Green51RectangularGraphFlats
open scoped Classical
variable {H Y : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod 2) H] [DecidableEq H]
    [Fintype Y] [AddCommGroup Y] [DecidableEq Y]

noncomputable def trials (T : Finset (H×Y)) : Finset (H×H×Y) := univ.biUnion fun x =>
  T.image fun w => (x,x+w.1,w.2)

noncomputable def found_labels (T : Finset (H×Y)) (f : H→Y) :=
  T.filter fun w => ∃ x, f x+f (x+w.1)=w.2

theorem trials_card (T : Finset (H×Y)) : (trials T).card≤Fintype.card H*T.card := by
  calc
    _ ≤ ∑ x : H, (T.image (fun w : H×Y => (x,x+w.1,w.2))).card := card_biUnion_le
    _ ≤ ∑ _x : H, T.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp

theorem trials_flip (T : Finset (H×Y)) {p} (hp : p∈trials T) : (p.2.1,p.1,p.2.2)∈trials T := by
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  refine mem_biUnion.mpr ⟨x+w.1,mem_univ _,mem_image.mpr ⟨w,hw,?_⟩⟩
  simp [add_assoc,ZModModule.add_self]

theorem trials_loopless {T : Finset (H×Y)} (nz : ∀ w∈T, w.1≠0) {p} (hp : p∈trials T) : p.1≠p.2.1 := by
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  simpa using nz w hw

theorem found_as_rows (T : Finset (H×Y)) (f : H→Y) :
    found_labels T f=(active_rows (trials T) f).image fun p => (p.1+p.2.1,p.2.2) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw,x,hx⟩ := mem_filter.mp hw
    refine mem_image.mpr ⟨(x,x+w.1,w.2),mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨w,hw,rfl⟩⟩,hx⟩,?_⟩
    simp [←add_assoc,ZModModule.add_self]
  · intro hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hm,ok⟩ := mem_filter.mp hp
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hm
    obtain ⟨w,htag,rfl⟩ := mem_image.mp hx
    simpa [found_labels,←add_assoc,ZModModule.add_self] using (show w∈T ∧ ∃ t, f t+f (t+w.1)=w.2 from ⟨htag,x,ok⟩)

theorem one_label_mass (T : Finset (H×Y)) {w : H×Y} (nw : w.1≠0) :
    (univ.filter fun f : H→Y => w∈found_labels T f).card*Fintype.card Y ≤ Fintype.card H*Fintype.card Y^Fintype.card H := by
  classical
  let C := trials {w}
  have cr : C.card ≤ Fintype.card H := by simpa [C] using trials_card ({w}:Finset (H×Y))
  refine (show _*Fintype.card Y ≤ C.card*Fintype.card Y^Fintype.card H from ?_).trans (Nat.mul_le_mul_right _ cr)
  simpa only [pow_one] using forest_frequency C 1 (univ.filter fun f : H→Y => w∈found_labels T f) (by
    intro f hf
    obtain ⟨x,ok⟩ := (mem_filter.mp (mem_filter.mp hf).2).2
    let p := (x,x+w.1,w.2)
    have hp : p∈C := mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨w,mem_singleton_self _,rfl⟩⟩
    exact ⟨[p],rfl,⟨by simpa [p] using nw,by simp [ends],trivial⟩,fun v hv => by
      have eq : v=p := by simpa using hv
      exact eq ▸ ⟨hp,ok⟩⟩)

theorem multi_label_mass (T : Finset (H×Y)) (nz : ∀ w∈T, w.1≠0) :
    (univ.filter fun f : H→Y => 1<(found_labels T f).card).card*Fintype.card Y^2 ≤
      (Fintype.card H*T.card)^2*Fintype.card Y^Fintype.card H := by
  classical
  let C := trials T
  refine (forest_frequency C 2 _ ?_).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (trials_card T) 2))
  intro f hf
  have big := (mem_filter.mp hf).2
  rw [found_as_rows] at big
  obtain ⟨w,hw,z,hz,ne⟩ := one_lt_card.mp big
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  obtain ⟨pC,op⟩ := mem_filter.mp hp
  obtain ⟨qC,oq⟩ := mem_filter.mp hq
  have lp := trials_loopless nz pC
  have lq := trials_loopless nz qC
  have apart : p.1∉ends [q] ∨ p.2.1∉ends [q] := by
    by_contra! both
    simp only [ends,mem_insert,notMem_empty,or_false] at both
    change f p.1+f p.2.1=p.2.2 at op
    change f q.1+f q.2.1=q.2.2 at oq
    rcases both with ⟨a|a,b|b⟩ <;> apply ne <;> simp_all [add_comm]
  have use (v : H×H×Y) (vc : v∈C) (ok : holds v f) (far : v.1∉ends [q]) :
      ∃ ps : List (H×H×Y), ps.length=2 ∧ fresh ps ∧ (∀ p∈ps, p∈C ∧ holds p f) :=
    ⟨[v,q],rfl,⟨trials_loopless nz vc,far,⟨lq,by simp [ends],trivial⟩⟩,fun p hp => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · exact ⟨vc,ok⟩
      · exact ⟨qC,oq⟩⟩
  rcases apart with h|h
  · exact use p pC op h
  · exact use (p.2.1,p.1,p.2.2) (trials_flip T pC) (by simpa only [holds,add_comm] using op) h

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.trials
#print axioms Green51RectangularGraphFlats.found_labels
#print axioms Green51RectangularGraphFlats.trials_card
#print axioms Green51RectangularGraphFlats.trials_flip
#print axioms Green51RectangularGraphFlats.trials_loopless
#print axioms Green51RectangularGraphFlats.found_as_rows
#print axioms Green51RectangularGraphFlats.one_label_mass
#print axioms Green51RectangularGraphFlats.multi_label_mass
