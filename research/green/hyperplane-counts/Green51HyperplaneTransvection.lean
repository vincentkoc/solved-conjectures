import Green51HyperplaneIncidences

/-! # Transport between the hyperplanes of a binary space -/

open scoped Pointwise

namespace Green51HyperplaneForms
open Finset
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- An elementary transvection exchanging two nonzero linear forms. -/
def swap (l m : G →ₗ[F] F) (v : G) (lv : l v=1) (mv : m v=1) : G ≃+ G := by
  let t := fun x : G => x + (l x + m x) • v
  have exchange (x) : l (t x) = m x ∧ m (t x) = l x := by
    simp only [t,map_add,map_smul,lv,mv,smul_eq_mul,mul_one]
    constructor
    · rw [←add_assoc,ZModModule.add_self,zero_add]
    · rw [add_left_comm,ZModModule.add_self,add_zero]
  have inv (x) : t (t x)=x := by
    change (x+(l x+m x) • v) + (l (t x)+m (t x)) • v=x
    rw [(exchange x).1,(exchange x).2,add_comm (m x) (l x),add_assoc,ZModModule.add_self,add_zero]
  refine {toFun := t, invFun := t, left_inv := inv, right_inv := inv, map_add' := ?_}
  intro x y
  dsimp [t]
  rw [map_add,map_add,add_add_add_comm (l x) (l y),add_smul,add_add_add_comm]

omit [Fintype G] [DecidableEq G] in
theorem swap_value (l m : G →ₗ[F] F) (v : G) (lv : l v=1) (mv : m v=1) (x : G) :
    m (swap l m v lv mv x)=l x := by
  change m (x+(l x + m x) • v)=l x
  simp only [map_add,map_smul,mv,smul_eq_mul,mul_one]
  rw [add_left_comm,ZModModule.add_self,add_zero]

omit [Fintype G] [Module F G] in
theorem transport_sumset (e : G ≃+ G) (S : Finset G) :
    (∃ A : Finset G, A+A=e.toEquiv.finsetCongr S) ↔ ∃ A : Finset G, A+A=S := by
  classical
  have sums (f : G ≃+ G) (A : Finset G) :
      f.toEquiv.finsetCongr (A+A)=f.toEquiv.finsetCongr A + f.toEquiv.finsetCongr A := by
    ext z
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hu
      exact mem_add.mpr ⟨f x,mem_map.mpr ⟨x,hx,rfl⟩,f y,mem_map.mpr ⟨y,hy,rfl⟩,(map_add f x y).symm⟩
    · intro h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨u+v,add_mem_add hu hv,map_add f u v⟩
  constructor
  · rintro ⟨A,eq⟩
    refine ⟨e.symm.toEquiv.finsetCongr A,?_⟩
    rw [←sums,eq]
    exact e.toEquiv.finsetCongr.symm_apply_apply S
  · rintro ⟨A,eq⟩
    exact ⟨e.toEquiv.finsetCongr A,by rw [←sums,eq]⟩

omit [DecidableEq G] in
theorem transport_plane {l m : G →ₗ[F] F} (e : G ≃+ G) (swap_value : ∀x, m (e x)=l x) (S : Finset G) :
    plane m ⊆ e.toEquiv.finsetCongr S ↔ plane l ⊆ S := by
  constructor
  · intro sub x hx
    have h := sub ((mem_plane m (e x)).2 ((swap_value x).trans ((mem_plane ..).1 hx)))
    simpa using h
  · intro sub y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    have h := sub ((mem_plane l x).2 ((swap_value x).symm.trans ((mem_plane ..).1 hy)))
    simpa using h

theorem homogeneous {l m : G →ₗ[F] F} (pl : l≠0) (pm : m≠0) : (bad l).card=(bad m).card := by
  classical
  by_cases eq : l=m
  · rw [eq]
  obtain ⟨v,lv,mv⟩ : ∃ v, l v=1 ∧ m v=1 := by
    obtain ⟨x,lx,mx⟩ := separates pl eq
    obtain ⟨y,my,ly⟩ := separates pm (Ne.symm eq)
    exact ⟨x+y,by simp [map_add,lx,ly],by simp [map_add,mx,my]⟩
  let e := swap l m v lv mv
  let f := e.toEquiv.finsetCongr
  have sees (S : Finset G) : f S ∈ bad m ↔ S ∈ bad l := by
    simp only [bad,mem_filter,mem_univ,true_and,incident]
    exact and_congr (transport_plane e (swap_value l m v lv mv) S) (not_congr (transport_sumset e S))
  have maps : (bad l).map f.toEmbedding = bad m := by
    ext S
    obtain ⟨T,rfl⟩ := f.surjective S
    simp [sees]
  rw [←maps,card_map]

end Green51HyperplaneForms

#print axioms Green51HyperplaneForms.swap
#print axioms Green51HyperplaneForms.swap_value
#print axioms Green51HyperplaneForms.transport_sumset
#print axioms Green51HyperplaneForms.transport_plane
#print axioms Green51HyperplaneForms.homogeneous
