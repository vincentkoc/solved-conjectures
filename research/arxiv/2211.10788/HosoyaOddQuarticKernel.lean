import HosoyaOddQuarticCommutators
import HosoyaOddQuarticSlopeSigns
import HosoyaOddQuarticRadicals

/-! Each of the two quartic signs can be reversed while the entire odd motion is fixed. -/
namespace Arxiv.«2211.10788».QuarticTests.Radicals
open Erdos478.FrobeniusCounts OddHosoyaAction
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

structure KernelFlip (r : Radicals K) (f : Aut K →* Motion n) (target : Bool) (h : Aut K) : Prop where
  motion : f h=1
  imaginary : h r.i=r.i
  five : h r.u=r.u
  eleven : h r.v=r.v
  source : h r.a=(if target then r.a else -r.a)
  dest : h r.b=(if target then -r.b else r.b)

theorem kernel_flips [NeZero n] [NeZero (4*n)] [NumberField K] [IsGalois ℚ K]
    (Z : Layer K (4*n)) (odd : Odd n) (h5 : 5∣n) (h11 : 11∣n) (r : Radicals K)
    (ri : r.i=imaginary Z) (ru : r.u=(Z.atDivisor (r:=4) rfl).disc)
    (rv : r.v=elevenRoot (Z.atDivisor (r:=4) rfl) (imaginary Z) h11) (target : Bool) :
    ∃ h : Aut K, KernelFlip r (Z.atDivisor (r:=4) rfl).action target h := by
  obtain ⟨g,h,k,G,H,J⟩ := basic_witnesses Z odd h5 h11
  simp only [←rv] at G H J
  simp only [←ri,←ru] at G H J
  have ni : -r.i≠r.i := by
    intro eq
    apply r.reference_ne g 0
    change r.i=0
    linear_combination -eq/2
  have nv : -r.v≠r.v := by
    intro eq
    apply r.reference_ne g 2
    change r.v=0
    linear_combination -eq/2
  cases target with
  | false =>
    obtain ⟨a,b⟩ := r.source_comm G.1 G.2.1 G.2.2 (H.1.trans_ne ni) H.2
    obtain ⟨i,u,v⟩ := r.comm_basics g h
    exact ⟨(comm g h)^n,motion_comm_pow _ g h,fixed_pow i n,fixed_pow u n,
      fixed_pow v n,negated_odd_pow a odd,fixed_pow b n⟩
  | true =>
    obtain ⟨a,b⟩ := r.target_comm G.1 G.2.1 G.2.2 J.1 (J.2.trans_ne nv)
    obtain ⟨i,u,v⟩ := r.comm_basics g k
    exact ⟨(comm g k)^n,motion_comm_pow _ g k,fixed_pow i n,fixed_pow u n,
      fixed_pow v n,fixed_pow a n,negated_odd_pow b odd⟩

#print axioms kernel_flips
end
end Arxiv.«2211.10788».QuarticTests.Radicals
