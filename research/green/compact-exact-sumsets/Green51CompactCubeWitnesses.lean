import Green51RegularSlopeSelection
import Green33BinarySyndromeTransport

/-! # Exact sumset complements in both binary dimension parities -/

open scoped Pointwise

open Finset Green33BinaryDirections
open scoped Classical Pointwise

namespace Green51ExactMasks

theorem padded_cube {n m r : ℕ} (pos : 0 < m) (dims : n+r = 2*m)
    (D : Finset (Cube n)) (zero : 0 ∉ D)
    (space : D.card * 2^r + 3 ≤ 2^m)
    (room : 2 * (D.card * 2^r) * (3 * 2^m + 96 * (D.card * 2^r)^2) < (2^m)^2) :
    ∃ W : Finset (Cube n), W+W = Dᶜ ∧ W.card ≤ 3 * 2^m + 96 * (D.card * 2^r)^2 := by
  classical
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have ksize : Fintype.card K = 2^m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m pos.ne')
  have twice (x : K × K) : x+x=0 := Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
  have amb (v : Cube n × Cube r) : v+v=0 := Prod.ext (cube_two _) (cube_two _)
  have order : Fintype.card (K × K) = Fintype.card (Cube n × Cube r) := by
    simp only [Fintype.card_prod,cube_card,ksize,←pow_add,dims,two_mul]
  obtain ⟨e⟩ := elementary_equiv twice amb order
  let T := (D ×ˢ (univ : Finset (Cube r))).map e.symm.toEmbedding
  have sz : T.card = D.card * 2^r := by simp [T,cube_card]
  have mem (x : K × K) : x ∈ T ↔ (e x).1 ∈ D := by
    change x ∈ (D ×ˢ (univ : Finset (Cube r))).map e.toEquiv.symm.toEmbedding ↔ _
    simp only [mem_map_equiv,Equiv.symm_symm,AddEquiv.coe_toEquiv,mem_product,mem_univ,and_true]
    rfl
  have nz : 0 ∉ T := fun h => zero (by simpa only [map_zero,Prod.fst_zero] using (mem 0).mp h)
  obtain ⟨B,cover,bc⟩ := plane_seed T nz (by rwa [sz,ksize]) (by rwa [sz,ksize])
  let P : K × K →+ Cube n := (AddMonoidHom.fst _ _).comp e.toAddMonoidHom
  refine ⟨B.image P,?_,card_image_le.trans (by simpa only [sz,ksize] using bc)⟩
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    apply mem_compl.mpr
    rw [←map_add]
    exact fun h => mem_compl.mp (cover ▸ add_mem_add hu hv) ((mem _).mpr h)
  · intro hz
    let w := e.symm (z,0)
    have pw : P w = z := congrArg Prod.fst (e.apply_symm_apply (z,0))
    have hw : w ∈ B+B := by
      rw [cover]
      exact mem_compl.mpr (fun h => mem_compl.mp hz (pw ▸ (mem _).mp h))
    obtain ⟨u,hu,v,hv,eq⟩ := mem_add.mp hw
    exact mem_add.mpr ⟨P u,mem_image_of_mem P hu,P v,mem_image_of_mem P hv,
      (map_add P u v).symm.trans ((congrArg P eq).trans pw)⟩

theorem cube_witness (n : ℕ) (D : Finset (Cube n)) (zero : 0 ∉ D)
    (space : 1600 * D.card + 4 ≤ 2^((n+1)/2)) (budget : D.card^2 ≤ 2^((n+1)/2)) :
    ∃ W : Finset (Cube n), W+W = Dᶜ ∧ W.card ≤ 3*2^((n+1)/2) + 384*D.card^2 := by
  let m := (n+1)/2
  let r := n%2
  have dims : n+r = 2*m := by dsimp [r,m];omega
  have pos : 0 < m := by
    by_contra! h
    have h0 : m=0 := by omega
    change 1600*D.card+4 ≤ 2^m at space
    rw [h0] at space
    simp at space
  have rle : r ≤ 1 := by dsimp [r];omega
  have pr : 2^r ≤ 2 := (Nat.pow_le_pow_right (by decide : 0 < 2) rle).trans_eq (by decide)
  have h : D.card*2^r ≤ 2*D.card := by simpa only [mul_comm 2] using Nat.mul_le_mul_left D.card pr
  have sq : (D.card*2^r)^2 ≤ 4*D.card^2 := by
    calc (D.card*2^r)^2 ≤ (2*D.card)^2 := Nat.pow_le_pow_left h 2
         _ = _ := by ring
  change 1600*D.card+4 ≤ 2^m at space
  change D.card^2 ≤ 2^m at budget
  have bound : 3*2^m + 96*(D.card*2^r)^2 ≤ 387*2^m := by omega
  have cap : 2*(D.card*2^r)*(3*2^m+96*(D.card*2^r)^2) < (2^m)^2 := by
    calc _ ≤ (4*D.card)*(387*2^m) := Nat.mul_le_mul (by omega) bound
         _ = (1548*D.card)*(2^m) := by ring
         _ < (2^m)*(2^m) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
         _ = _ := by ring
  obtain ⟨W,eq,sz⟩ := padded_cube pos dims D zero (by omega) cap
  exact ⟨W,eq,sz.trans (by dsimp only [m] at *;omega)⟩

end Green51ExactMasks

#print axioms Green51ExactMasks.padded_cube
#print axioms Green51ExactMasks.cube_witness
