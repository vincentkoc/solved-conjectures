import Green33EvenOrderFifthResidue
import Green33BinaryCosetCertificates

/-! Identifying the group-ring residue with the integer residue in
the finite table uses only the two good bit values. -/
namespace Green33EvenOrderDefect

theorem residue_bits (k d a b n:ℕ) (u c x y:Fin 2) :
    let j:Fin 60:=⟨k%60,Nat.mod_lt _ (by decide)⟩
    (quotientCard u:ℤ)*d-k=bias u j c →
    a=level j+3*x.val → b=level j+3*y.val →
    (n:ZMod 5)=residue5 k (fixedCount u) (3-fixedCount u) d (quotientCard u) a b →
    (n:ℤ)%5=predicted u j c x y := by
  let j:Fin 60:=⟨k%60,Nat.mod_lt _ (by decide)⟩
  change (quotientCard u:ℤ)*d-k=bias u j c → a=level j+3*x.val → b=level j+3*y.val →
    _ → (n:ℤ)%5=predicted u j c x y
  intro balance fa fb actual
  have kk:(j.val:ZMod 5)=k:=by
    apply ZMod.val_injective
    simp only [ZMod.val_natCast,j];omega
  have bp:=congrArg (fun z:ℤ=>(z:ZMod 5)) balance
  push_cast at bp
  unfold predicted
  apply (ZMod.intCast_eq_intCast_iff' _ _ 5).mp
  rw [fa,fb] at actual
  dsimp only [residue5] at actual
  push_cast at actual ⊢
  rw [kk,←bp]
  have five:(5:ZMod 5)=0:=by decide
  fin_cases u <;> norm_num [fixedCount] at actual ⊢ <;> rw [actual]
  · linear_combination -(↑(level j)+3*(y.val:ZMod 5))*five

#print axioms residue_bits
end Green33EvenOrderDefect
