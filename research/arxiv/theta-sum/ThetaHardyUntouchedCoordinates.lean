import ThetaHardyIndependentShifts

/-! A bounded function of selected coordinates leaves all other one-prime damping factors intact. -/
noncomputable section
open Real
namespace Arxiv.«2501.03234».ThetaHardyUntouchedCoordinates
open ThetaHardyIndependentShifts ThetaHardyPrimeLinearization ThetaHardyPrimeDamping

def retained (D : Finset ℕ) (s : List Choice) := s.filter (fun c => c.prime∈D)
def freeCount (D : Finset ℕ) (l : List Prime) := (l.filter (fun p => p.1∉D)).length

theorem bound (l : List Prime) (D : Finset ℕ) (a : Choice → ℂ) (A : List Choice → ℂ)
    {ρ H : ℝ} (hp : 0≤ρ) (hH : 0≤H) (un : ∀ c,‖a c‖≤1) (cap : ∀ s,‖A s‖≤H)
    (damp : ∀ p∈l,‖single a p‖≤ρ) :
    ‖draw l (fun s => (s.map a).prod*A (retained D s))‖≤ρ^(freeCount D l)*H := by
  induction l generalizing A with
  | nil => simpa [draw,freeCount,retained] using cap []
  | cons p l ih =>
    have rest := fun q hq => damp q (List.mem_cons_of_mem p hq)
    let c (v : (ZMod p.1)ˣ) : Choice := ⟨p.1,p.2,v⟩
    by_cases hit : p.1∈D
    · have cnt : freeCount D (p::l)=freeCount D l := by simp [freeCount,hit]
      rw [cnt]
      apply cmean_le p.2
      intro v
      have eq (s : List Choice) : ((c v::s).map a).prod*A (retained D (c v::s))=
          a (c v)*((s.map a).prod*A (c v::retained D s)) := by simp [retained,c,hit,mul_assoc]
      change ‖draw l (fun s => ((c v::s).map a).prod*A (retained D (c v::s)))‖≤_
      simp only [eq,linear,norm_mul]
      apply (mul_le_mul_of_nonneg_right (un _) (norm_nonneg _)).trans
      rw [one_mul]
      exact ih (fun s => A (c v::s)) (fun s => cap _) rest
    · have cnt : freeCount D (p::l)=freeCount D l+1 := by simp [freeCount,hit]
      let Y := draw l (fun s => (s.map a).prod*A (retained D s))
      have eq (v : (ZMod p.1)ˣ) (s : List Choice) :
          ((c v::s).map a).prod*A (retained D (c v::s))=
          a (c v)*((s.map a).prod*A (retained D s)) := by simp [retained,c,hit,mul_assoc]
      change ‖cmean p.2 (fun v => draw l (fun s => ((c v::s).map a).prod*A (retained D (c v::s))))‖≤_
      simp only [eq,linear]
      change ‖cmean p.2 (fun v => a (c v)*Y)‖≤_
      have id : cmean p.2 (fun v => a (c v)*Y)=Y*single a p := by
        simpa only [mul_comm Y,single,c] using cmean_mul p.2 Y (fun v => a (c v))
      rw [id,norm_mul,cnt,pow_succ]
      have iy : ‖Y‖≤ρ^(freeCount D l)*H := ih A cap rest
      apply (mul_le_mul iy (damp p (by simp)) (norm_nonneg _) (mul_nonneg (pow_nonneg hp _) hH)).trans_eq
      ring

#print axioms bound
end Arxiv.«2501.03234».ThetaHardyUntouchedCoordinates
