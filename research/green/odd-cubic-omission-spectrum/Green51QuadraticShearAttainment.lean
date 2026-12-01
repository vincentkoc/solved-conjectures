import Green51CubicTraceKernel
import Green51SumsetPatternThreshold

/-! # Exact attainment by quadratic shears of a shared cubic -/

open scoped Pointwise

open Finset Green51FibreGraphs
open scoped Classical

namespace Green51CubicOmissions

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem shear_attainment {m r : ℕ} (dim : Module.finrank F K=m) (room : r ≤ m)
    (odd : Algebra.trace F K 1=1) :
    ∃ c : Fin r → K,
      (missed (fun i : Option (Fin r) => cubic 1 (i.elim 0 c) 0 0)).card =
        (2^(m-r)-1)*2^(m-1) := by
  classical
  obtain ⟨P,onto⟩ := drop_coordinates room
  let e : K ≃ₗ[F] Cube m := LinearEquiv.ofFinrankEq (R := F) _ _ (by
    change Module.finrank F K=Module.finrank F (Cube m)
    simp [Cube,dim])
  let L := P.comp e.toLinearMap
  have ls : Function.Surjective L := onto.comp e.surjective
  let Q := Algebra.trace F K
  have qs : Function.Surjective Q := Algebra.trace_surjective F K
  have each (i : Fin r) : ∃ c : K,∀ x : K,(L x) i=Q (c*x) := by
    let row := (LinearMap.proj i).comp L
    exact Green51GoldForms.represent Q (Algebra.trace_ne_zero F K) row
  choose c ok using each
  refine ⟨c,?_⟩
  let B (i : Option (Fin r)) := i.elim 0 c
  let M := phases (fun _ : Option (Fin r) => (1:K)) B (fun _ => 0)
  have row (i : Option (Fin r)) (p : K×K) : M p i=Q p.2+Q (B i*p.1) := by
    change Q ((p.2+B i*p.1+0*p.1^2)/1)=_
    simp [map_add]
  have kernel (p : K×K) : M p=0 ↔ L p.1=0 ∧ Q p.2=0 := by
    constructor
    · intro h
      have h0 := congrFun h none
      have qt : Q p.2=0 := by simpa only [row,B,Option.elim,zero_mul,map_zero,add_zero,Pi.zero_apply] using h0
      refine ⟨funext (fun i => ?_),qt⟩
      have hi := congrFun h (some i)
      rw [row,qt,zero_add] at hi
      exact (ok i _).trans hi
    · rintro ⟨lp,qt⟩
      funext i;rw [row,qt,zero_add]
      cases i with
      | none => simp [B]
      | some i => exact ((ok i p.1).symm.trans (congrFun lp i))
  have lrank : Module.finrank F L.ker=m-r := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ls,finrank_top,dim] at h
    have rdim : Module.finrank F (Cube r)=r := by simp [Cube]
    omega
  have qrank : Module.finrank F Q.ker=m-1 := by
    have h := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr qs,finrank_top,Module.finrank_self,dim] at h
    omega
  let S := univ.filter (fun x : K => L x=0)
  let T := univ.filter (fun y : K => Q y=0)
  have s0 : (0:K) ∈ S := mem_filter.mpr ⟨mem_univ _,map_zero _⟩
  have cut : univ.filter (fun p : K×K => p.1≠0 ∧ M p=0)=S.erase 0 ×ˢ T := by
    ext p
    simp only [S,T,mem_product,mem_erase,mem_filter,mem_univ,true_and,kernel,and_assoc]
  rw [missed_coordinates (fun _ => 1) B (fun _ => 0) (fun _ => 0) (fun _ => one_ne_zero) odd]
  trans (S.erase 0 ×ˢ T).card
  · rw [←cut];congr 1;ext p;simp only [mem_filter,mem_univ,true_and,M]
  rw [card_product,card_erase_of_mem s0]
  change ((univ.filter (fun x => L x=0)).card-1)*(univ.filter (fun y => Q y=0)).card=_
  rw [zero_count,zero_count,lrank,qrank]

end Green51CubicOmissions

#print axioms Green51CubicOmissions.shear_attainment
