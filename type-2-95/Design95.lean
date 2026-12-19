-- Lean 4.9.0. No imports or external data.
abbrev Row := List Nat
def smallRows : List Row :=
  [[2,5,21,22,29],[0,1,8,23,33],[0,10,15,19,28],[7,21,33,36,38]]
def starters : List Row :=
  [[36,72,71,21],[55,73,52,108],[93,22,3,90],
   [1,76,116,45],[6,29,115,68],[18,63,123,65]]
def lastRow : Row := [36,52,93,111]
def mults : Row := [1,10,26]
def sp (i : Nat) := 74+i%21+95*(i/21)
def point (i x : Nat) := (i%4/2)*95+(i%2)*37+x%37
def smallBlocks : List Row :=
  smallRows.bind fun r => (List.range 21).map fun j =>
    r.map fun x => sp (21*(x/21)+(x+j)%21)
def innerBlocks : List Row :=
  (List.range 4).bind fun i =>
    let a := [1,5].get! (i%2)
    let e := [3,2,1,0].get! i
    (List.range 37).map fun j =>
      (mults.map fun h => point i (j+h*a)) ++ [point e j, point (e+1) j]
def family (r : Row) (offset : Nat) : List Row :=
  [0,2].bind fun i => mults.map fun h =>
    let s := if i == 0 && h == 1 then offset else 0
    r.map fun x => (x/37+i)%4*37+(h*x+s)%37
def shift (r : Row) (t : Nat) := r.map fun x => point (x/37) (x+t)
def baseRows : List Row :=
  (starters.enum.bind fun p => family p.2 ([1,19,18,0,0,0].get! p.1)) ++ [lastRow]
def rounds : List (List Row) :=
  ((List.range 37).map fun t => baseRows.map fun r => shift r t) ++
  (((family lastRow 0).drop 1).map fun r => (List.range 37).map (shift r))
def design : List Row :=
  smallBlocks ++ innerBlocks ++ (rounds.enum.bind fun p => p.2.map fun r => sp p.1 :: r)

def ordered (r : Row) : List Nat :=
  r.bind fun x => (r.filter (fun y => x != y)).map fun y => 190*x+y
def allowed (x y : Nat) : Bool := x != y && (x+95)%190 != y
def shape (r : Row) : Bool := r.length == 5 && r.eraseDups.length == 5 && r.all (fun x => x < 190)
def counts : Array Nat := Id.run do
  let mut a := Array.mkArray (190*190) 0
  for r in design do
    for p in ordered r do
      a := a.set! p (a.get! p + 1)
  return a

theorem schedule95 :
    design.length = 1786 ∧ design.all shape = true ∧
    ((List.range 190).all fun x => (List.range 190).all fun y =>
      counts.get! (190*x+y) == (if allowed x y then 1 else 0)) = true := by
  native_decide
#print axioms schedule95

def List.sum (xs : List Nat) := xs.foldl Nat.add 0
def pairCode (x y : Nat) : Nat := 1 <<< (y*(y-1)/2+x)
def target : Nat := (1 <<< 17955) - 1 - ((List.range 95).map fun i => pairCode i (i+95)).sum
def blockMask (r : Row) : Nat :=
  (r.map fun y => ((r.filter fun x => x < y).map fun x => pairCode x y).sum).sum
def masks := design.map blockMask
theorem finiteCertificate :
    design.length = 1786 ∧ design.all shape = true ∧
    masks.foldl (· ||| ·) 0 = target ∧ masks.foldl (· + ·) 0 = target := by
  native_decide
#print axioms finiteCertificate
