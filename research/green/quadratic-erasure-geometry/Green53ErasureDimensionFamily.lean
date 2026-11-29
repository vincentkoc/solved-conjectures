import Green53ErasureReindex
import Green53InitialHalfErasure
import Green53RecursiveErasureModel
import Green53BalancedQuadraticExtremizers

/-! # Balanced binary quadratic partitions realizing every column cone -/

open scoped Pointwise

open Green53QuadraticProfiles Green53CommonShiftSpace
namespace Green53ErasedGeometry

local notation "F" => ZMod 2

theorem erasure_models (u j : ℕ) : ∃ k, 2*k=(u+1+j)*(u+1+j+1) ∧
    Nonempty (ErasureModel (Fin j) (Binary u) (Binary k) (Binary (u+1+j))) := by
  induction j with
  | zero =>
    obtain ⟨n,dim,⟨E⟩⟩ := balanced_models u
    let U := F × (Binary u × Binary n)
    let m := 1+u+n
    let e : U ≃ₗ[F] Binary m := (Module.finBasisOfFinrankEq F U (n:=m) (by
      simp [U,Binary,m,Module.finrank_prod,Nat.add_assoc])).equivFun
    let j : (F × Binary u) ≃ₗ[F] Binary (u+1) := (Module.finBasisOfFinrankEq F _ (n:=u+1) (by
      simp [Binary,Module.finrank_prod,Nat.add_comm])).equivFun
    refine ⟨m,?_,⟨reindex_model (first_erasure E) e j (Equiv.refl _)⟩⟩
    dsimp only [m];nlinarith
  | succ j ih =>
    obtain ⟨k,dim,⟨E⟩⟩ := ih
    let d := u+1+j
    let U := F × (Binary d × Binary k)
    let m := 1+d+k
    let e : U ≃ₗ[F] Binary m := (Module.finBasisOfFinrankEq F U (n:=m) (by
      simp [U,d,Binary,m,Module.finrank_prod,Nat.add_assoc])).equivFun
    let g : (F × Binary d) ≃ₗ[F] Binary (d+1) := (Module.finBasisOfFinrankEq F _ (n:=d+1) (by
      simp [Binary,Module.finrank_prod,Nat.add_comm])).equivFun
    let i : Option (Fin j) ≃ Fin (j+1) := Fintype.equivFinOfCardEq (by simp)
    refine ⟨m,?_,⟨reindex_model (extend_erasure E) e g i⟩⟩
    dsimp only [m,d];nlinarith

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.erasure_models
