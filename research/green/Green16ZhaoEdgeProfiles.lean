import Green16BinaryZhaoEquivalence
import Green16DifferenceFibreCubes

/-! # Coefficient profiles on triples of directed binary edges -/

namespace Green16ZhaoEdgeProfiles

open Green16 Green16BinaryDigitCollisions Green16CarryFreeZhaoEncoding Green16DifferenceFibreCubes
open Green16BinaryZhaoEquivalence

def hits {n : ℕ} (b : ℕ) (t : Triple (Edge n)) : Prop :=
  code b t.1.1+2*code b t.2.1.1+3*code b t.2.2.2=
  code b t.1.2+2*code b t.2.1.2+3*code b t.2.2.1

def trivial {n : ℕ} (b : ℕ) (t : Triple (Edge n)) : Prop :=
  IsTrivialZhaoSolution (code b t.1.1) (code b t.2.1.1) (code b t.2.2.2)
    (code b t.1.2) (code b t.2.1.2) (code b t.2.2.1)

theorem hits_iff {b n : ℕ} (hb : 7≤b) (t : Triple (Edge n)) :
    hits b t ↔ shift t.1=shift t.2.1 ∧ shift t.1=shift t.2.2 :=
  encoded_iff hb ..

theorem trivial_iff {b n : ℕ} (hb : 7≤b) (t : Triple (Edge n)) (h : hits b t) :
    trivial b t ↔ shift t.1=0 ∨ repeated t := by
  obtain ⟨p,q⟩ := (hits_iff hb t).mp h
  obtain ⟨⟨x,u⟩,⟨y,v⟩,⟨w,z⟩⟩ := t
  change diff x u=diff y v at p
  change diff x u=diff w z at q
  change IsTrivialZhaoSolution .. ↔ diff x u=0 ∨ ((x,u)=(y,v) ∧ (x,u)=(w,z))
  rw [profile (by omega : 1<b)]
  constructor
  · rintro (⟨xu,_,_⟩|⟨xy,xw,uv,uz⟩)
    · exact Or.inl ((zero_iff ..).mpr xu)
    · exact Or.inr ⟨Prod.ext xy uv,Prod.ext xw uz⟩
  · rintro (zero|⟨xy,xw⟩)
    · exact Or.inl ⟨(zero_iff ..).mp zero,(zero_iff ..).mp (p.symm.trans zero),
        ((zero_iff ..).mp (q.symm.trans zero)).symm⟩
    · exact Or.inr ⟨congrArg Prod.fst xy,congrArg Prod.fst xw,congrArg Prod.snd xy,congrArg Prod.snd xw⟩

theorem genuine {b n : ℕ} (hb : 7≤b) (t : Triple (Edge n)) :
    hits b t ∧ ¬trivial b t ↔
    (shift t.1=shift t.2.1 ∧ shift t.1=shift t.2.2) ∧ shift t.1≠0 ∧ ¬repeated t := by
  constructor
  · rintro ⟨h,nt⟩
    exact ⟨(hits_iff hb t).mp h,not_or.mp (fun e => nt ((trivial_iff hb t h).mpr e))⟩
  · rintro ⟨eq,nz,nr⟩
    have h := (hits_iff hb t).mpr eq
    exact ⟨h,fun ht => ((trivial_iff hb t h).mp ht).elim nz nr⟩

end Green16ZhaoEdgeProfiles

#print axioms Green16ZhaoEdgeProfiles.genuine
