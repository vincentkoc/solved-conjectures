import HosoyaEvenQuadraticSigns
import HosoyaEvenConductorExponents

/-! Missing squares in the rational cyclotomic field of conductor 5n. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial IsCyclotomicExtension HosoyaEvenRadicals OddHosoyaAction.QuadraticPeriod
noncomputable section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem missing_squares {n : ℕ} (hn : 0<n) (ev : Even n)
    {E : Type*} [Field E] [CharZero E] [Algebra ℚ E] [IsCyclotomicExtension {5*n} ℚ E] :
    (¬4∣n → (¬∃ y : E,y^2= -1) ∧ (¬∃ y : E,y^2=11)) ∧
    (¬11∣n → (¬∃ y : E,y^2= -11) ∧ (¬∃ y : E,y^2=11)) := by
  let M := 220*n
  let C := CyclotomicField M ℚ
  have hm : 0<M := by dsimp [M];omega
  have hd : 0<5*n := by omega
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero (M:ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  let : IsCyclotomicExtension {M} ℚ C := CyclotomicField.isCyclotomicExtension M ℚ
  obtain ⟨z,pz⟩ := exists_isPrimitiveRoot ℚ C (Set.mem_singleton M) hm.ne'
  obtain ⟨w,pw⟩ := exists_isPrimitiveRoot ℚ E (Set.mem_singleton (5*n)) hd.ne'
  have dv : 5*n∣M := ⟨44,by dsimp [M];ring⟩
  obtain ⟨v,pv⟩ := primitive_at_divisor hm dv pz
  obtain ⟨f,hf⟩ := conductor_embedding hd pw pv
  obtain ⟨i,pi⟩ := primitive_at_divisor hm (show 4∣M from ⟨55*n,by dsimp [M];ring⟩) pz
  obtain ⟨t,pt⟩ := primitive_at_divisor hm (show 11∣M from ⟨20*n,by dsimp [M];ring⟩) pz
  let τ := period 11 t
  have i2 := fourth_square pi
  have τ2 : τ^2=(-11:C) := eleven_sq pt
  have prod2 : (i*τ)^2=(11:C) := by rw [mul_pow,i2,τ2];ring
  have ni : i≠0 := by intro h;norm_num [h] at i2
  have nt : τ≠0 := by intro h;norm_num [h] at τ2
  have aut {a : ℕ} (unit : a.Coprime M) (fixbase : a ≡ 1 [MOD 5*n]) :
      ∃ g : Gal(C/ℚ),(∀ x,g (f x)=f x) ∧ (∀ x : C,x^M=1 → g x=x^a) := by
    obtain ⟨g,act⟩ := conductor_action (C:=C) hm unit
    have fixed : g v=v := by simpa using sublevel_action act hd dv fixbase pv
    exact ⟨g,fixes_conductor hd pw f g (by simpa only [hf] using fixed),act⟩
  constructor
  · intro lack
    obtain ⟨a,unit,base,eleven,four⟩ := flip_four_exponent ev lack
    obtain ⟨g,fix,act⟩ := aut unit base
    obtain ⟨_,flip,stay,_⟩ := period_signs act pi pt
    have gi := flip four
    have gt : g τ=τ := stay eleven
    exact ⟨square_obstruction f.toRingHom (g:=g.toRingHom) fix ni (by simpa using i2) gi,
      square_obstruction f.toRingHom (g:=g.toRingHom) fix (mul_ne_zero ni nt) (by change (i*τ)^2=f (11:E);rw [map_ofNat];exact prod2)
        (by change g (i*τ)=_;rw [map_mul,gi,gt,neg_mul])⟩
  · intro lack
    obtain ⟨a,unit,base,four,eleven⟩ := flip_eleven_exponent lack
    obtain ⟨g,fix,act⟩ := aut unit base
    obtain ⟨stay,_,_,flip⟩ := period_signs act pi pt
    have gi := stay four
    have gt : g τ= -τ := flip eleven
    exact ⟨square_obstruction f.toRingHom (g:=g.toRingHom) fix nt (by change τ^2=f (-11:E);rw [map_neg,map_ofNat];exact τ2) gt,
      square_obstruction f.toRingHom (g:=g.toRingHom) fix (mul_ne_zero ni nt) (by change (i*τ)^2=f (11:E);rw [map_ofNat];exact prod2)
        (by change g (i*τ)=_;rw [map_mul,gi,gt,mul_neg])⟩

#print axioms missing_squares
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
