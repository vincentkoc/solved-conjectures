import Green51DyadicSupportDensity

/-! # Pointed partial derivative charts of every sufficiently large prescribed size -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green50Downsets Green51SparseRootExamples Green51ReciprocalLabels
open scoped Classical Pointwise

theorem recenter {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    [AddCommGroup V] [Module (ZMod 2) V] {S : Finset W} {f : W→V} (ne : S.Nonempty)
    (good : CompleteOn S f) :
    ∃ (T : Finset W) (g : W→V), T.card=S.card ∧ 0∈T ∧ g 0=0 ∧ CompleteOn T g := by
  obtain ⟨a,ha⟩ := ne
  let T := S.image fun x => x+a
  let g := fun w => f (w+a)+f a
  refine ⟨T,g,card_image_of_injective _ (fun _ _ h => add_right_cancel h),
    mem_image.mpr ⟨a,ha,ZModModule.add_self _⟩,by simp [g,ZModModule.add_self],?_⟩
  intro w nw v
  obtain ⟨x,hx,hy,eq⟩ := good w nw v
  have xx : x+a+a=x := by rw [add_assoc,ZModModule.add_self,add_zero]
  have yy : x+a+w+a=x+w := by rw [add_right_comm x a w,add_assoc (x+w),ZModModule.add_self,add_zero]
  refine ⟨x+a,mem_image_of_mem _ hx,mem_image.mpr ⟨x+w,hy,add_right_comm ..⟩,?_⟩
  dsimp only [g]
  rw [xx,yy,add_add_add_comm,ZModModule.add_self,add_zero,eq]

theorem pointed_support {n d : ℕ} (hn : 2≤n) (large : 32*2^n≤d) :
    ∃ (h : ℕ) (S : Finset (Cube h)) (f : Cube h→Cube n),
      S.card=d ∧ 2^h < 2*d ∧ 0∈S ∧ f 0=0 ∧ CompleteOn S f := by
  classical
  let E := GaloisField 2 n
  letI : NeZero n := ⟨by omega⟩
  letI : Fintype E := Fintype.ofFinite _
  have ce : Fintype.card E=2^n := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2),GaloisField.finrank 2 (by omega : n≠0),ZMod.card]
  have four := Nat.pow_le_pow_right (by decide : 0<2) hn
  obtain ⟨m,S,g,sz,bound,all⟩ := dense_support (K:=E) (d:=d) (by omega) (by omega)
  let W := E×(Cube 2×Cube m)
  let v := LinearEquiv.ofFinrankEq (R:=ZMod 2) E (Cube n)
    (by rw [GaloisField.finrank 2 (by omega : n≠0)]; simp [Cube])
  let h := Module.finrank (ZMod 2) W
  let w := LinearEquiv.ofFinrankEq (R:=ZMod 2) W (Cube h) (by simp [Cube,h])
  let g' := v ∘ g ∘ w.symm
  have comp : CompleteOn (S.image w) g' := by
    intro b nb y
    obtain ⟨z,rfl⟩ := w.surjective b
    obtain ⟨j,rfl⟩ := v.surjective y
    obtain ⟨x,hx,hy,eq⟩ := all z (fun e => nb (by simp [e])) j
    refine ⟨w x,mem_image_of_mem w hx,by simpa using mem_image_of_mem w hy,?_⟩
    change v (g (w.symm (w x))) + v (g (w.symm (w x + w z)))=v j
    rw [←w.map_add,w.symm_apply_apply,w.symm_apply_apply,←v.map_add,eq]
  have count : (S.image w).card=d := (card_image_of_injective _ w.injective).trans sz
  obtain ⟨T,f,ct,zt,zf,good⟩ := recenter (card_pos.mp (by omega)) comp
  have order : 2^h = Fintype.card W := by simpa [Cube] using (Fintype.card_congr w.toEquiv).symm
  exact ⟨h,T,f,ct.trans count,order ▸ bound,zt,zf,good⟩

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.recenter
#print axioms Green51MultiplicativeRootSizes.pointed_support
