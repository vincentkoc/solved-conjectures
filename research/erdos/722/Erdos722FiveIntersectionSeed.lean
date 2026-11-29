import Erdos722SmallIncidenceCertificates

/-! A labelled cyclic Steiner system on 17 points from its 68 incidence columns. -/
namespace Erdos722.FiveIntersectionSpectrum
open Finset SmallOrders

/-- Point rows of the translates modulo 17 of the four starters in the note. -/
def rows : List ℕ := [1048575, 34358689823, 70334400168417, 17944270401965602, 1135119071744897604, 17312755335408177192, 56602653611484451841, 94722676332552275076, 224047629580135139588, 153669689109966831682, 63131620179301636240, 124539334071987544112, 186364025886181034056, 29474986876180660737, 101903268196102849296, 226595836829429309570, 196221916177127449864]

def pattern : Finset (Finset (Fin 17)) := blocks rows 68

theorem pattern_design : pattern.IsBlockDesign 3 5 := by
  apply design_of_incidence_rows
  · intro j hj
    exact (by decide +kernel : ∀ i : Fin 68, rows.countP (·.testBit i.val)=5) ⟨j,hj⟩
  · decide +kernel

#print axioms pattern_design
end Erdos722.FiveIntersectionSpectrum
