import Green51ProjectiveWords

/-! # Maps to lower even-dimensional projective cubes -/

namespace Green51ProjectiveWords
open Finset Green53ParityThreshold
def shorten (m n:ℕ) (x:Fin (m+n) → F) (i : Fin m) : F :=
  x (Fin.castAdd n i)+∑ j:Fin n,x (Fin.natAdd m j)

theorem shorten_add (m n:ℕ) (x y:Fin (m+n) → F) :
    shorten m n (x+y)=shorten m n x+shorten m n y := by
  funext i;simp [shorten,sum_add_distrib,add_add_add_comm]

theorem step_shorten (k h:ℕ) (i:Option (Fin (2*k+2*h))) :
    ∃ j:Option (Fin (2*k)), shorten (2*k) (2*h)
      (i.elim (fun _ => (1:F)) (fun a => Pi.single a 1)) = step k j := by
  have d (i:Fin (2*k)) (j:Fin (2*h)) : Fin.castAdd (2*h) i ≠ Fin.natAdd (2*k) j := by
    intro eq
    have v := congrArg Fin.val eq
    change i.val=2*k+j.val at v
    omega
  have r (j:Fin (2*h)) (i:Fin (2*k)) := (d i j).symm
  cases i with
  | none =>
    refine ⟨none,?_⟩
    funext j
    simp [shorten,step,nsmul_eq_mul,show (2:F)=0 by decide]
  | some i =>
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
    cases a with
    | inl a =>
      refine ⟨some a,?_⟩
      funext j
      simp [shorten,step,Pi.single_apply,d,r]
    | inr b =>
      refine ⟨none,?_⟩
      funext j
      simp [shorten,step,Pi.single_apply,d,r]

theorem downward {P J:Type*} [AddCommGroup P] (v:J → P) {l k:ℕ}
    (le:l≤k) (maps:MapsTo v k) : MapsTo v l := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨f,good⟩ := maps
  let e : Fin (2*l+2*h) ≃ Fin (2*(l+h)) := finCongr (by omega)
  let lift (x:X (l+h)) := fun i => x (e i)
  let u (x:P) := shorten (2*l) (2*h) (lift (f x))
  refine ⟨u,fun x q => ?_⟩
  obtain ⟨p,eq⟩ := good x q
  let p' := p.map e.symm
  have ident : lift (step (l+h) p)=p'.elim (fun _ => 1) (fun a => Pi.single a 1) := by
    funext i
    cases p with
    | none => rfl
    | some j =>
      have iff : e i=j ↔ i=e.symm j := ⟨fun h => e.injective (h.trans (e.apply_symm_apply j).symm),
        fun h => by rw [h,e.apply_symm_apply]⟩
      simp [lift,step,p',Pi.single_apply,iff]
  obtain ⟨j,hj⟩ := step_shorten l h p'
  refine ⟨j,?_⟩
  change shorten _ _ (lift (f (x+v q)))=shorten _ _ (lift (f x))+step l j
  rw [eq]
  change shorten _ _ (lift (f x)+lift (step (l+h) p))=_
  rw [shorten_add,ident,hj]
end Green51ProjectiveWords

#print axioms Green51ProjectiveWords.shorten
#print axioms Green51ProjectiveWords.shorten_add
#print axioms Green51ProjectiveWords.step_shorten
#print axioms Green51ProjectiveWords.downward
