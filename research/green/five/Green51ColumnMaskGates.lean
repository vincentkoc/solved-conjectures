import Green51BooleanColumns

/-! # A covering certificate on sixteen possible columns -/

namespace Green51BooleanTable
inductive Gate where
  | input (i:ℕ) | top | bot | both (a b:Gate) | either (a b:Gate) | parity (a b:Gate)

def read (bits:ℕ → Bool) : Gate → Bool
  | .input i => bits i
  | .top => true
  | .bot => false
  | .both a b => read bits a && read bits b
  | .either a b => read bits a || read bits b
  | .parity a b => xor (read bits a) (read bits b)

def table : Gate → ℕ
  | .input i => column 16 i
  | .top => 2^65536-1
  | .bot => 0
  | .both a b => table a &&& table b
  | .either a b => table a ||| table b
  | .parity a b => table a ^^^ table b

def Bounded : Gate → Prop
  | .input i => i<16
  | .both a b | .either a b | .parity a b => Bounded a ∧ Bounded b
  | .top | .bot => True

theorem table_read {bits:ℕ → Bool} {r:ℕ} (hr:r<65536)
    (matchBit:∀ i<16,(column 16 i).testBit r=bits i) (f:Gate) (h:Bounded f) :
    (table f).testBit r=read bits f := by
  induction f with
  | input i => exact matchBit i h
  | top => simp [table,read,hr]
  | bot => simp [table,read]
  | both x y hx hy => simp [table,read,hx h.1,hy h.2]
  | either x y hx hy => simp [table,read,hx h.1,hy h.2]
  | parity x y hx hy => simp [table,read,hx h.1,hy h.2]

def columns : List ℕ := [7,11,13,14,15,19,21,22,23,25,26,27,28,29,30,31]
def axis (i:ℕ) := (List.range 16).filter (fun j => (columns[j]!).testBit i)
def any : List Gate → Gate := List.foldr Gate.either .bot
def every : List Gate → Gate := List.foldr Gate.both .top
def sumBits : List Gate → Gate := List.foldr Gate.parity .bot
def pairs : List Gate → Gate
  | [] => .bot
  | g::s => .either (.both g (any s)) (pairs s)
def inputFrom (idx:List ℕ) := idx.map Gate.input
def lower := every (((List.range 5).map (fun i => pairs (inputFrom (axis i)))) ++
  (List.range 5).flatMap (fun i => (List.range i).map (fun j =>
    any (inputFrom ((List.range 16).filter (fun v => xor ((columns[v]!).testBit i) ((columns[v]!).testBit j)))))))
def onePattern (a b:ℕ) := every ((List.range 5).map (fun i =>
  .either (sumBits (inputFrom ((axis i).filter (fun j => !(a.testBit j)))))
    (sumBits (inputFrom ((axis i).filter (fun j => !(b.testBit j)))))))
def masks : List (ℕ×ℕ) := [(16640,7919),(49184,8156),(36930,28461),(30774,1665),(9260,3010),(51220,9539),(3338,58081),(808,9296),(434,5120),(35189,28808),(15392,470),(25892,587),(38955,18116),(2066,41604),(32772,5515),(3624,61715),(71,8376),(50368,6667),(8417,16398),(34074,4645),(42528,13),(18144,2307),(7172,41009),(59908,1186),(2841,38114),(2120,36997),(12492,19218),(22532,42370),(26648,36960)]
def covered := any (masks.map (fun p => onePattern p.1 p.2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
theorem exhaustive : table lower &&& table covered=table lower := by decide +kernel

end Green51BooleanTable

#print axioms Green51BooleanTable.Gate
#print axioms Green51BooleanTable.read
#print axioms Green51BooleanTable.table
#print axioms Green51BooleanTable.Bounded
#print axioms Green51BooleanTable.table_read
#print axioms Green51BooleanTable.columns
#print axioms Green51BooleanTable.axis
#print axioms Green51BooleanTable.any
#print axioms Green51BooleanTable.every
#print axioms Green51BooleanTable.sumBits
#print axioms Green51BooleanTable.pairs
#print axioms Green51BooleanTable.inputFrom
#print axioms Green51BooleanTable.lower
#print axioms Green51BooleanTable.onePattern
#print axioms Green51BooleanTable.masks
#print axioms Green51BooleanTable.covered
#print axioms Green51BooleanTable.exhaustive
