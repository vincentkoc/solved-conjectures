import HosoyaEvenQuadraticSigns

/-! The golden quadratic field introduces a degree-two extension unless five
already divides the rational cyclotomic conductor. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial IsCyclotomicExtension HosoyaEvenRadicals OddHosoyaAction.QuadraticPeriod
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem no_five_square {n : ℕ} (hn : 0<n) (miss : ¬5∣n)
    {F : Type*} [Field F] [CharZero F] [Algebra ℚ F] [IsCyclotomicExtension {n} ℚ F] :
    ¬∃ y : F,y^2=5 := by
  let M := 5*n
  let D := CyclotomicField M ℚ
  have hm : 0<M := by dsimp [M];omega
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero (M:ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  let : IsCyclotomicExtension {M} ℚ D := CyclotomicField.isCyclotomicExtension M ℚ
  obtain ⟨z,pz⟩ := exists_isPrimitiveRoot ℚ D (Set.mem_singleton M) hm.ne'
  obtain ⟨u,pu⟩ := exists_isPrimitiveRoot ℚ F (Set.mem_singleton n) hn.ne'
  have dn : n∣M := dvd_mul_left ..
  have d5 : 5∣M := dvd_mul_right ..
  obtain ⟨v,pv⟩ := primitive_at_divisor hm dn pz
  obtain ⟨w,pw⟩ := primitive_at_divisor hm d5 pz
  obtain ⟨f,hf⟩ := conductor_embedding hn pu pv
  have pp : Nat.Prime 5 := by decide
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder (pp.coprime_iff_not_dvd.mpr miss) 2 1
  have cp {d b : ℕ} (eq : a ≡ b [MOD d]) (co : b.Coprime d) : a.Coprime d := by
    change Nat.gcd a d=1
    rw [Nat.gcd_comm,Nat.gcd_rec d a,show a%d=b%d from eq,←Nat.gcd_rec d b,Nat.gcd_comm]
    exact co
  have ua : a.Coprime M := (cp ha (by decide)).mul_right (cp hb (by simp))
  obtain ⟨g,act⟩ := conductor_action (C:=D) hm ua
  have fix := fixes_conductor hn pu f g (by rw [hf];simpa using sublevel_action act hn dn hb pv)
  let q := period 5 w
  have qq : q^2=(5:D) := five_sq pw
  have nq : q≠0 := by intro h;norm_num [h] at qq
  have non : ¬IsSquare (2 : ZMod 5) := by decide
  have ch := quadraticChar_neg_one_iff_not_isSquare.mpr non
  let two : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have plus := sublevel_action act (by decide) d5 ha pw
  have e := map_period pw g.toRingHom two (by change g w=w^2;exact plus)
  change g q=(quadraticChar (ZMod 5) 2:D)*q at e
  rw [ch,Int.cast_neg,Int.cast_one,neg_one_mul] at e
  exact square_obstruction f.toRingHom (g:=g.toRingHom) fix nq
    (by change q^2=f (5:F);rw [map_ofNat];exact qq) e

#print axioms no_five_square
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
