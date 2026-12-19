-- Lean 4.9.0. No imports or external data.
def dataCORE : List (List Nat) := [[0, 1, 4, 24, 30], [0, 2, 14, 21, 33], [0, 13, 15, 25, 26], [0, 11, 17, 32, 34], [9, 18, 23, 31, 34], [0, 10, 18, 28], [0, 16, 22, 27]]
def dataSMALL : List (List Nat) := [[0, 8, 26, 30, 37], [8, 16, 17, 25, 27], [0, 2, 33, 41, 42], [1, 5, 12, 25, 33]]
def dataA : List (List Nat) := [[9, 22, 28, 36], [10, 24, 29, 37], [11, 23, 30, 41], [9, 25, 32, 42], [10, 20, 34, 43], [11, 24, 27, 44], [9, 18, 33, 43], [10, 22, 35, 44], [11, 26, 28, 39]]
def dataB : List (List Nat) := [[0, 2, 28, 42], [15, 22, 32, 37], [10, 21, 31, 44], [5, 17, 24, 30], [3, 14, 18, 25], [4, 12, 16, 36], [7, 23, 29, 33], [9, 26, 38, 43], [11, 13, 19, 35]]
def dataC : List (List Nat) := [[0, 3, 10, 42], [11, 24, 36, 41], [6, 20, 27, 31], [8, 18, 32, 37], [7, 12, 40, 44], [19, 22, 30, 43], [2, 5, 25, 39], [1, 16, 26, 29], [4, 17, 23, 33]]
def dataPI : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 3, 6, 1, 4, 7, 2, 5, 8], [1, 0, 8, 4, 3, 2, 7, 6, 5], [8, 1, 0, 3, 2, 4, 7, 6, 5]]
def dataF : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 3, 4, 4, 3, 2, 1, 3, 4], [3, 1, 3, 1, 2, 4, 3, 1, 1], [4, 4, 2, 3, 1, 3, 2, 4, 3]]
def dataM : List Nat := [1, 2, 4, 2]
def dataS : List Nat := [0, 1, 0, 1]
abbrev Row := List Nat
def point (i c y : Nat) := 115*(i%2) + 45*(i/2) + 9*(c%5) + y%9
def sp (x : Nat) := 90 + 115*(x/25) + x%25
def smallBlocks : List Row :=
  (dataSMALL.bind fun r => (List.range 5).bind fun u => (List.range 5).map fun v =>
    r.map fun x => sp (25*(x/25)+5*((x/5+u)%5)+(x+v)%5)) ++
  ((List.range 2).bind fun i => (List.range 2).bind fun m => (List.range 5).map fun v =>
    (List.range 5).map fun u => sp (25*i+5*u+(m*u+v)%5))
def coreBlocks (r : Row) : List Row :=
  (List.range 5).bind fun c => (List.range 9).map fun t =>
    r.map fun x => point (x/9) c (x+t)
def innerBlocks : List Row :=
  ((dataCORE.take 5).bind coreBlocks) ++
  ([1,2,3].bind fun i => (List.range 9).map fun y => (List.range 5).map fun c => point i c y)
def addSlope (x k i : Nat) :=
  let a := k%3
  let b := k/3
  let (u,v) := [(0,0),(a,b),(3-b,a),(a+3-b,a+b)].get! i
  (x+u)%3+3*((x/3+v)%3)
def transverse (k j c : Nat) : List Row :=
  (List.range 9).map fun x => (List.range 4).map fun i =>
    point i (c+j*((dataF.get! i).get! x)) ((dataM.get! i)*((dataPI.get! i).get! (addSlope x k i)))
def pureBlocks (k c i : Nat) : List Row :=
  let rows := if i == 0 then (dataA.drop (k*3)).take 3 else if i == 2 then dataC else dataB
  rows.bind fun r => (if i == 0 then List.range 3 else [k]).map fun t =>
    r.map fun x => point i (c+x/9+5-dataS.get! i) ((dataM.get! i)*(x%9+3*t))
def rounds : List (List Row) :=
  ((dataCORE.drop 5).map coreBlocks) ++
  ((List.range 9).bind fun k => [1,2,3,4].bind fun j =>
    if k < 3 && j == 1 then
      (List.range 5).map fun c =>
        transverse k j c ++ ((List.range 4).bind fun i => pureBlocks k c i)
    else [(List.range 5).bind (transverse k j)])
def design : List Row :=
  smallBlocks ++ innerBlocks ++ (rounds.enum.bind fun p => p.2.map fun r => sp p.1 :: r)

def ordered (r : Row) : List Nat :=
  r.bind fun x => (r.filter (fun y => x != y)).map fun y => 230*x+y
def allowed (x y : Nat) : Bool := x != y && (x+115)%230 != y
def shape (r : Row) : Bool := r.length == 5 && r.eraseDups.length == 5 && r.all (fun x => x < 230)
def counts : Array Nat := Id.run do
  let mut a := Array.mkArray (230*230) 0
  for r in design do
    for p in ordered r do
      a := a.set! p (a.get! p + 1)
  return a

theorem schedule115 :
    design.length = 2622 ∧ design.all shape = true ∧
    ((List.range 230).all fun x => (List.range 230).all fun y =>
      counts.get! (230*x+y) == (if allowed x y then 1 else 0)) = true := by
  native_decide
#print axioms schedule115

def List.sum (xs : List Nat) := xs.foldl Nat.add 0
def pairCode (x y : Nat) : Nat := 1 <<< (y*(y-1)/2+x)
def target : Nat := (1 <<< 26335) - 1 - ((List.range 115).map fun i => pairCode i (i+115)).sum
def blockMask (r : Row) : Nat :=
  (r.map fun y => ((r.filter fun x => x < y).map fun x => pairCode x y).sum).sum
def masks := design.map blockMask
theorem finiteCertificate :
    design.length = 2622 ∧ design.all shape = true ∧
    masks.foldl (· ||| ·) 0 = target ∧ masks.foldl (· + ·) 0 = target := by
  native_decide
#print axioms finiteCertificate
