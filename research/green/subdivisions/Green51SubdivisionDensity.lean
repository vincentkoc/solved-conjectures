import Green51SubdivisionCutMaps
import Green51DirectionDensity

/-! # Density bounds for avoiding the subdivided directions -/

namespace Green51OddSubdivision
open Finset Green53ParityThreshold Green51RetractionBoundary Green51FanoLinePacking
open Green51CircuitBall Green51GirthFrame Green51Hyperplane
open scoped Pointwise Classical

theorem projected_omissions {k:ℕ} (z : Fin (2*k+1) → F)
    (one : (univ.filter (fun i => z i=0)).card=1) :
    (fun i:Fin (2*k) => z i.castSucc) ∉ ball k 0 + ball k 0 := by
  classical
  obtain ⟨p,hp⟩ := card_eq_one.mp one
  have vanish (i) : z i = 0 ↔ i=p := by
    have h : i ∈ univ.filter (fun i => z i=0) ↔ i∈({p}:Finset _) := by rw [hp]
    simpa using h
  have nz (i) (h:i≠p) : z i=1 :=
    (show ∀ a:F,a=0 ∨ a=1 by decide) (z i) |>.resolve_left (fun q => h ((vanish i).mp q))
  by_cases last : p=Fin.last (2*k)
  · have eq : (fun i:Fin (2*k) => z i.castSucc)=top k := by
      funext i
      exact nz _ (last ▸ Fin.castSucc_ne_last i)
    rw [eq];exact top_missing k
  · let a := p.castPred last
    have eq : (fun i:Fin (2*k) => z i.castSucc)=almost a := by
      funext i
      by_cases yes : i=a
      · subst i
        have v : a.castSucc=p := Fin.castSucc_castPred _ _
        simp [almost,top,Pi.single_apply,(vanish _).2 v,show (1+1:F)=0 by decide]
      · have no : i.castSucc≠p := by
          have v : a.castSucc=p := Fin.castSucc_castPred _ _
          rw [←v]
          exact fun h => yes (Fin.castSucc_injective _ h)
        simp [almost,top,Pi.single_apply,yes,Ne.symm yes,nz _ no]
    rw [eq];exact almost_missing a

theorem density_window {s k:ℕ} (size : width s=2*k+1) :
    (∃ A:Finset (G s), (∀ d∈D s, d∉A+A) ∧
      Fintype.card (G s)*2^(2*k) ≤
        2*A.card*2^(2*k)+Fintype.card (G s)*(2*k).choose k) ∧
    ∀ B:Finset (G s), (∀ d∈D s,d∉B+B) →
      2*B.card*2^(2*(3*s+1))+Fintype.card (G s)*(2*(3*s+1)).choose (3*s+1)
        ≤ Fintype.card (G s)*2^(2*(3*s+1)) := by
  classical
  constructor
  · obtain ⟨L,hw⟩ := realize (size ▸ width_feasible s)
    let T : (Fin (2*k+1) → F) →ₗ[F] Cube k := LinearMap.pi (fun i => LinearMap.proj i.castSucc)
    have omitted (d:G s) (mem:d∈D s) : (T.comp L) d ∉ ball k 0 + ball k 0 := by
      obtain ⟨q,_,rfl⟩ := mem_map.mp mem
      apply projected_omissions
      have h := hw 0 q
      rw [Green51OddWordPaths.one_errors] at h
      simpa using h
    obtain ⟨A,avoid,h⟩ := Green51DirectionDensity.pullback (D s) (ball k 0) (T.comp L) omitted
    simp only [Fintype.card_fun,Fintype.card_fin,F,ZMod.card,Nat.add_zero] at h
    have model : 2*(ball k 0).card+(2*k).choose k=2^(2*k) := by
      simpa using (hamming_ball_data k 0).1
    exact ⟨A,avoid,by nlinarith only [h,congrArg (fun n => Fintype.card (G s)*n) model]⟩
  · intro B avoid
    apply Green51DirectionDensity.circuit_upper (shortest s) _ (fun c hc => avoid c ((shortest s).1 hc))
    rw [(metrics s).2.1]
    omega
end Green51OddSubdivision

#print axioms Green51OddSubdivision.projected_omissions
#print axioms Green51OddSubdivision.density_window
