import Green33TilingDilation

/-! The unit-divisor case of Sands's exclusion theorem, and the elementary
two-coordinate argument placing a factor in a proper congruence class. -/
namespace Green33TilingObstruction
open Finset
open scoped Classical

def noUnitDiff {N:ℕ} (A:Finset (ZMod N)):Prop:=
  ∀ a∈A,∀ b∈A,¬IsUnit (a-b)

theorem unit_exclusion {N:ℕ} [NeZero N] (large:1<N) (A B:Finset (ZMod N)) (tile:direct A B) :
    noUnitDiff A ∨ noUnitDiff B := by
  by_contra! fail
  unfold noUnitDiff at fail
  obtain ⟨one,two⟩:=fail
  push Not at one two
  obtain ⟨a,ha,b,hb,D⟩:=one
  obtain ⟨c,hc,d,hd,E⟩:=two
  let u:=E.unit*D.unit⁻¹
  have val:(u:ZMod N)*(a-b)=c-d:=by
    have he:u*D.unit=E.unit:=by simp [u]
    have cast:=congrArg (fun z:(ZMod N)ˣ=>(z:ZMod N)) he
    simpa only [Units.val_mul,D.unit_spec,E.unit_spec] using cast
  have good:u.val.val.Coprime (Fintype.card (ZMod N)):=by
    rw [ZMod.card,←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val];exact u.isUnit
  have inj:=dilation_injective A B tile u.val.val good
  have eq:((⟨a,ha⟩,⟨d,hd⟩):A×B)=(⟨b,hb⟩,⟨c,hc⟩):=@inj (⟨a,ha⟩,⟨d,hd⟩) (⟨b,hb⟩,⟨c,hc⟩) (show u.val.val • a+d=u.val.val • b+c by
    simp only [nsmul_eq_mul,ZMod.natCast_zmod_val]
    rw [mul_sub] at val;linear_combination val)
  have ab:a=b:=congrArg (fun x:A×B=>(x.1:ZMod N)) eq
  have nz:Nontrivial (ZMod N):=by
    let _ : Fact (1<N):=⟨large⟩
    infer_instance
  exact D.ne_zero (sub_eq_zero.mpr ab)

def constantOn {G K:Type*} (A:Finset G) (f:G→K):Prop:=∃ z,∀ a∈A,f a=z

private theorem coordinate_class {G K J:Type*} [Nonempty K] [Nonempty J] (A:Finset G) (f:G→K) (g:G→J)
    (pairs:∀ a∈A,∀ b∈A,f a=f b ∨ g a=g b): constantOn A f ∨ constantOn A g := by
  by_cases all:∀ a∈A,∀ b∈A,f a=f b
  · left
    rcases A.eq_empty_or_nonempty with h|⟨a,ha⟩
    · exact ⟨Classical.arbitrary _,by simp [h]⟩
    exact ⟨f a,fun b hb=>all b hb a ha⟩
  push Not at all
  obtain ⟨a,ha,b,hb,ne⟩:=all
  have same:=(pairs a ha b hb).resolve_left ne
  refine Or.inr ⟨g a,fun c hc=>?_⟩
  rcases pairs c hc a ha with ca|ca
  · rcases pairs c hc b hb with cb|cb
    · exact (ne (ca.symm.trans cb)).elim
    exact cb.trans same.symm
  exact ca

def residue {N p:ℕ} (div:p∣N):ZMod N→+ZMod p:=(ZMod.castHom div (ZMod p)).toAddMonoidHom

private theorem residue_eq {N p:ℕ} [NeZero N] (div:p∣N) (a b:ZMod N) (zero:p∣(a-b).val):
    residue div a=residue div b := by
  apply sub_eq_zero.mp
  rw [←map_sub,←ZMod.natCast_zmod_val (a-b)]
  change (ZMod.castHom div (ZMod p)) ((a-b).val:ℕ)=0
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  exact zero

theorem common_prime {N:ℕ} [NeZero N] (a b:ZMod N) (h:¬IsUnit (a-b)):
    ∃ r:ℕ,r.Prime ∧ ∃ div:r∣N,residue div a=residue div b := by
  rw [←ZMod.natCast_zmod_val (a-b),ZMod.isUnit_iff_coprime] at h
  obtain ⟨r,pr,zero,div⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
  exact ⟨r,pr,div,residue_eq div a b zero⟩

theorem two_prime_class {N p q:ℕ} [NeZero N] (hp:p∣N) (hq:q∣N)
    (support:∀ r,r.Prime → r∣N → r=p ∨ r=q) (A:Finset (ZMod N)) (unit:noUnitDiff A) :
    constantOn A (residue hp) ∨ constantOn A (residue hq) := by
  apply coordinate_class
  intro a ha b hb
  obtain ⟨r,hr,div,e⟩:=common_prime a b (unit a ha b hb)
  rcases support r hr div with rfl|rfl
  · exact Or.inl e
  exact Or.inr e

#print axioms unit_exclusion
#print axioms two_prime_class
end Green33TilingObstruction
