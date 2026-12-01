import HosoyaNormOddCharacterSectors

/-! Binary CRT independence for two blocks of affine coordinates. -/
namespace Arxiv.«2211.10788».NormEuler
open Finset OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def splitDegree (a b : ℕ) : Option Unit → ℕ
  | none => a
  | some _ => b

theorem split_mean {a b : ℕ} [NeZero a] [NeZero b] (cop : a.Coprime b)
    (f : Motion a → ℝ) (g : Motion b → ℝ) :
    uniform (Motion (a*b)) (fun M => f (M.reduce (dvd_mul_right a b))*g (M.reduce (dvd_mul_left b a)))=
      uniform (Motion a) f*uniform (Motion b) g := by
  let d := splitDegree a b
  let w : (i : Option Unit) → Motion (d i) → ℝ
    | none => f
    | some _ => g
  have cp : Pairwise fun i j => (d i).Coprime (d j) := by
    rintro (_|⟨⟩) (_|⟨⟩) ne
    · exact (ne rfl).elim
    · exact cop
    · exact cop.symm
    · exact (ne rfl).elim
  let nz : ∀ i,NeZero (d i) := fun i => by cases i <;> first | exact ‹NeZero a› | exact ‹NeZero b›
  let big : NeZero (∏ i,d i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (nz i).out⟩
  have law := Motion.coprime_product d cp w
  have transport (N : ℕ) [NeZero N] (eq : (∏ i,d i)=N) (da : a∣N) (db : b∣N) :
      uniform (Motion N) (fun M => f (M.reduce da)*g (M.reduce db))=
        uniform (Motion a) f*uniform (Motion b) g := by
    subst N
    simp only [Fintype.prod_option,Fintype.prod_unique,w] at law
    exact law
  exact transport _ (by simp [Fintype.prod_option,d,splitDegree]) _ _

#print axioms split_mean
end
end Arxiv.«2211.10788».NormEuler
