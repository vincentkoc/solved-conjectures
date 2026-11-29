import Green51SecantTermination
import Green51SecantRanks

/-! # The Mullin–Stanton bound for binary linear separation -/

namespace Green51SecantProjection
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem separate_span (U : Submodule F G) {c:ℕ} (room:Module.finrank F U ≤ c) :
    ∃ L : G →ₗ[F] (Fin c → F), ∀ x∈U, L x=0 → x=0 := by
  classical
  let b := Module.finBasis F U
  let C : U →ₗ[F] (Fin c → F) := LinearMap.pi (fun i =>
    if h:i.val<Module.finrank F U then b.coord ⟨i.val,h⟩ else 0)
  obtain ⟨L,eq⟩ := C.exists_extend
  refine ⟨L,fun x hx hz => ?_⟩
  let u : U := ⟨x,hx⟩
  have z : C u=0 := (LinearMap.congr_fun eq u).symm.trans hz
  have u0 : u=0 := by
    apply b.equivFun.injective
    ext j
    let i : Fin c := ⟨j.val,lt_of_lt_of_le j.isLt room⟩
    have t := congrFun z i
    change (if h:j.val<Module.finrank F U then b.coord ⟨j.val,h⟩ else 0) u=0 at t
    rw [dif_pos j.isLt] at t
    simpa using t
  exact congrArg Subtype.val u0

theorem separate (D:Finset G) (nz:0∉D) (c:ℕ)
    (budget:D.card+c+2 < rank D+2^(c+1)) :
    ∃ L:G →ₗ[F] (Fin c → F),∀ x∈D,L x≠0 := by
  obtain ⟨f,nz',full,saving⟩ := terminal D nz
  let E := D.image f
  have sz : E.card+1=2^rank E := closed_size nz' full
  have h : rank E ≤ c := by
    by_contra! large
    have grow := power_gap (a:=c+1) (b:=rank E) large
    change E.card + rank D ≤ D.card + rank E at saving
    omega
  obtain ⟨M,good⟩ := separate_span (Submodule.span F (E:Set G)) h
  refine ⟨M.comp f,fun x hx bad => ?_⟩
  have mem : f x∈E := mem_image_of_mem f hx
  exact nz' (good _ (Submodule.subset_span mem) bad ▸ mem)
end Green51SecantProjection

#print axioms Green51SecantProjection.separate_span
#print axioms Green51SecantProjection.separate
