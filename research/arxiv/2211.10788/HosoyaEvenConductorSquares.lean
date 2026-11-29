import HosoyaEvenMissingSquares
import HosoyaEvenSquareRelationCount

/-! Square classes for an even Hosoya phase contained in the rational 5n-th cyclotomic field. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial IsCyclotomicExtension HosoyaEvenRadicals OddHosoyaAction.QuadraticPeriod
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem conductor_square_classes {n : ℕ} (hn : 0<n) (ev : Even n)
    {E D : Type*} [Field E] [CharZero E] [Field D] [CharZero D] [Algebra ℚ D]
    [IsCyclotomicExtension {5*n} ℚ D] (f : E →+* D) {z : E} (p : IsPrimitiveRoot z n) :
    ((∃ y : E,y^2= -1) ↔ 4∣n) ∧ ((∃ y : E,y^2= -11) ↔ 11∣n) ∧
    ((∃ y : E,y^2=11) ↔ 4∣n ∧ 11∣n) := by
  have iroot (h : 4∣n) : ∃ y : E,y^2= -1 := by
    obtain ⟨u,hu⟩ := primitive_at_divisor hn h p
    exact ⟨u,fourth_square hu⟩
  have troot (h : 11∣n) : ∃ y : E,y^2= -11 := by
    obtain ⟨u,hu⟩ := primitive_at_divisor hn h p
    exact ⟨_,eleven_sq hu⟩
  obtain ⟨four,eleven⟩ := missing_squares (E:=D) hn ev
  have transport {c : ℤ} (h : ∃ y : E,y^2=(c:E)) : ∃ y : D,y^2=(c:D) := by
    obtain ⟨y,hy⟩ := h
    exact ⟨f y,by rw [←map_pow,hy,map_intCast]⟩
  refine ⟨⟨fun h => by by_contra miss;apply (four miss).1;simpa using transport (c:= -1) (by simpa using h),iroot⟩,
    ⟨fun h => by by_contra miss;apply (eleven miss).1;simpa using transport (c:= -11) (by simpa using h),troot⟩,?_,?_⟩
  · intro h
    have r : ∃ y : D,y^2=11 := by simpa using transport (c:=11) (by simpa using h)
    exact ⟨by by_contra miss;exact (four miss).2 r,by by_contra miss;exact (eleven miss).2 r⟩
  · rintro ⟨hi,ht⟩
    obtain ⟨u,hu⟩ := iroot hi
    obtain ⟨v,hv⟩ := troot ht
    exact ⟨u*v,by rw [mul_pow,hu,hv];ring⟩

theorem conductor_square_count {n : ℕ} (hn : 0<n) (ev : Even n)
    {E D : Type*} [Field E] [CharZero E] [Field D] [CharZero D] [Algebra ℚ D]
    [IsCyclotomicExtension {5*n} ℚ D] (f : E →+* D) {z : E} (p : IsPrimitiveRoot z n) :
    squareCount E=(if 4∣n then 2 else 1)*(if 11∣n then 2 else 1) := by
  obtain ⟨i,t,b⟩ := conductor_square_classes hn ev f p
  by_cases h4 : 4∣n <;> by_cases h11 : 11∣n <;> simp [squareCount,i,t,b,h4,h11]

#print axioms conductor_square_classes
#print axioms conductor_square_count
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
