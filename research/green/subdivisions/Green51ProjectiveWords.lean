import Green51RetractionBoundary

/-! # Projective cube generators and binary words with one agreement -/

namespace Green51ProjectiveWords
open Finset Green53ParityThreshold
open scoped Classical
abbrev X (k:ℕ) := Fin (2*k) → F

def step (k:ℕ) : Option (Fin (2*k)) → X k
  | none => fun _ => 1
  | some i => Pi.single i 1

def encode {k:ℕ} (x:X k) (i:Option (Fin (2*k))) : F := (∑ a,x a)+i.elim 0 x

theorem encode_add {k:ℕ} (x y:X k) (i) :
    encode (x+y) i=encode x i+encode y i := by
  cases i <;> simp [encode,Finset.sum_add_distrib,add_add_add_comm]

theorem encode_step {k:ℕ} (i j:Option (Fin (2*k))) :
    encode (step k i) j = if i=j then 0 else 1 := by
  cases i with
  | none =>
    cases j <;> simp [encode,step,nsmul_eq_mul,show (2:F)=0 by decide]
  | some a =>
    cases j with
    | none => simp [encode,step,Pi.single_apply]
    | some b =>
      by_cases eq:a=b <;> simp [encode,step,Pi.single_apply,eq,Ne.symm,show (1+1:F)=0 by decide]

def decode {k:ℕ} (z : Option (Fin (2*k)) → F) : X k := fun j => z (some j)+z none

theorem decode_add {k:ℕ} (x y:Option (Fin (2*k)) → F) :
    decode (x+y)=decode x+decode y := by funext j; simp [decode,add_add_add_comm]

theorem decode_missing {k:ℕ} (i:Option (Fin (2*k))) :
    (decode (fun j => if i=j then 0 else 1) : X k)=step k i := by
  funext a
  cases i with
  | none => simp [decode,step]
  | some i =>
    by_cases eq:i=a <;> simp [decode,step,Pi.single_apply,eq,Ne.symm,show (1+1:F)=0 by decide]

variable {P J:Type*} [AddCommGroup P] (v:J → P)
def MapsTo (k:ℕ) : Prop :=
  ∃ f : P → X k, ∀ x j,∃ i, f (x+v j)=f x+step k i

theorem maps_iff (k:ℕ) :
    MapsTo v k ↔ ∃ w:P → Option (Fin (2*k)) → F, ∀ x j,
      (univ.filter (fun i => w (x+v j) i=w x i)).card = 1 := by
  classical
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun x => encode (f x),fun x j => ?_⟩
    obtain ⟨i,eq⟩ := h x j
    have hit : univ.filter (fun a => encode (f (x+v j)) a=encode (f x) a)={i} := by
      ext a
      by_cases e:i=a
      · subst a; simp [eq,encode_add,encode_step]
      · simp [eq,encode_add,encode_step,e,Ne.symm e]
    rw [hit,card_singleton]
  · rintro ⟨w,hw⟩
    refine ⟨fun x => decode (w x),fun x j => ?_⟩
    obtain ⟨i,one⟩ := card_eq_one.mp (hw x j)
    have ex (a) : w (x+v j) a=w x a ↔ i=a := by
      have eq : a∈univ.filter (fun z => w (x+v j) z=w x z) ↔ a∈({i}:Finset _) := by rw [one]
      simpa [eq_comm] using eq
    have b : ∀ a b:F,a≠b → a=b+1 := by decide
    have diff : w (x+v j)=w x+(fun a => if i=a then 0 else 1) := by
      funext a
      by_cases e:i=a
      · simpa [e] using (ex a).2 e
      · simpa [e] using b _ _ (fun h => e ((ex a).1 h))
    refine ⟨i,?_⟩
    change decode (w (x+v j))=decode (w x)+step k i
    rw [diff,decode_add,decode_missing]
end Green51ProjectiveWords

#print axioms Green51ProjectiveWords.X
#print axioms Green51ProjectiveWords.step
#print axioms Green51ProjectiveWords.encode
#print axioms Green51ProjectiveWords.encode_add
#print axioms Green51ProjectiveWords.encode_step
#print axioms Green51ProjectiveWords.decode
#print axioms Green51ProjectiveWords.decode_add
#print axioms Green51ProjectiveWords.decode_missing
#print axioms Green51ProjectiveWords.MapsTo
#print axioms Green51ProjectiveWords.maps_iff
