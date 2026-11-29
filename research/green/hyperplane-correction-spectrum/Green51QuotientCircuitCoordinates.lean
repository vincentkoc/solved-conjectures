import Green51CircuitSignPatterns

/-! # Splitting off the span of a shortest odd circuit in a binary cube -/

open scoped Pointwise

open Finset Green50Downsets Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51CircuitQuantization

theorem pull_circuit {n h : ℕ} {C D : Finset (Cube n)} (c : ShortestOddCircuit D C)
    (F₀ : Cube h →ₗ[F] Cube n) (inj : Function.Injective F₀)
    (covers : ∀ d∈C, ∃ x, F₀ x=d) :
    ∃ B : Finset (Cube h), B.map ⟨F₀,inj⟩=C ∧ ShortestOddCircuit B B := by
  let B := univ.filter (fun x : Cube h => F₀ x ∈ C)
  let b : Cube h ↪ Cube n := ⟨F₀,inj⟩
  have image : B.map b=C := by
    ext d
    constructor
    · rintro hd
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hd
      exact (mem_filter.mp hx).2
    · intro hd
      obtain ⟨x,rfl⟩ := covers d hd
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩
  have size : B.card=C.card := by rw [←image,card_map]
  have add (S : Finset (Cube h)) : (∑ d ∈ S.map b,d)=F₀ (∑ x ∈ S,x) := by
    rw [map_sum];simp [b]
  have zero : (∑ x∈B,x)=0 := by
    apply inj
    rw [map_zero,←add,image,c.2.2.1]
  refine ⟨B,image,Subset.rfl,size ▸ c.2.1,zero,?_⟩
  intro S sub odd zs
  have incl : S.map b ⊆ D := (image ▸ (map_subset_map.mpr sub) : S.map b⊆C).trans c.1
  have oc : Odd (S.map b).card := by simpa using odd
  have small := c.2.2.2 _ incl oc (by rw [add,zs,map_zero])
  simpa [←size] using small

theorem coordinates {n : ℕ} {C D : Finset (Cube n)} (c : ShortestOddCircuit D C) :
    ∃ h t : ℕ, h+1=C.card ∧ t+h=n ∧
      ∃ e : (Cube t × Cube h) ≃ₗ[F] Cube n, ∃ B : Finset (Cube h),
        ShortestOddCircuit B B ∧ Submodule.span F (B : Set (Cube h))=⊤ ∧
        B.map ⟨fun b => e (0,b),fun x y hxy => congrArg Prod.snd (e.injective hxy)⟩=C := by
  let W := Submodule.span F (C : Set (Cube n))
  obtain ⟨P,comp⟩ := W.exists_isCompl
  let h := finrank F W
  let t := finrank F P
  let u := LinearEquiv.ofFinrankEq (R:=F) (Cube h) W (by rw [finrank_fin_fun])
  let v := LinearEquiv.ofFinrankEq (R:=F) (Cube t) P (by rw [finrank_fin_fun])
  let e := (v.prodCongr u).trans (P.prodEquivOfIsCompl W comp.symm)
  have ranks : t+h=n := by
    have z := e.finrank_eq
    simpa [Module.finrank_prod,Green50Downsets.Cube] using z
  let f : Cube h →ₗ[F] Cube n := e.toLinearMap.comp (LinearMap.inr F (Cube t) (Cube h))
  have spec (b : Cube h) : f b = (u b).val := by
    change (v 0).val+(u b).val=_
    simp
  have inj : Function.Injective f := by intro x y eq; exact congrArg Prod.snd (e.injective eq)
  have covers (d : Cube n) (hd : d∈C) : ∃ b, f b=d := by
    let w : W := ⟨d,Submodule.subset_span hd⟩
    exact ⟨u.symm w,by rw [spec,u.apply_symm_apply]⟩
  obtain ⟨B,image,cb⟩ := pull_circuit c f inj covers
  have size : B.card=C.card := by rw [←image,card_map]
  have rank : h+1=C.card := circuit_rank c
  have top : Submodule.span F (B : Set (Cube h))=⊤ := Submodule.eq_top_of_finrank_eq (by
    have hb := circuit_rank cb
    rw [finrank_fin_fun]
    omega)
  exact ⟨h,t,rank,ranks,e,B,cb,top,image⟩

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.pull_circuit
#print axioms Green51CircuitQuantization.coordinates
