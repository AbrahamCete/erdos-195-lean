import Erdos195.MultiplierFrame
import Lean.Elab.Command

/-!
# Elaboration of the multiplier proof

Rows with three or four coordinates mean the corresponding application
of `Frame.cycle` or `Frame.four`. A derived row is 0, the number of ordered
pairs, those pairs (the premises of the implication to False), and the
one-based row numbers of the previous implications to use in order.
Each step except the last derives a comparison by `Frame.rev`. The last
step supplies every premise of a prior implication, and so gives False.

This is a proof *writer*. It has no oracle role: the declarations
submitted to Lean for checking contain only lambda terms, applications,
let-bindings and reflexivity proofs of the numerical side conditions.
-/

namespace Erdos195.Multiplier.Replay

open Lean

abbrev Pair := Nat × Nat

structure Context where
  width : Expr
  cap : Expr

def field (q : Context) (name : Name) (depth : Nat) : Expr :=
  mkApp3 (mkConst name) q.width q.cap (mkBVar depth)

def atom (q : Context) (depth : Nat) (p : Pair) : Expr :=
  mkApp2 (field q ``Frame.R depth) (mkRawNatLit p.1) (mkRawNatLit p.2)

def checked : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``true)

def rowName (i : Nat) : Name :=
  Name.str `Erdos195.Multiplier.Trace s!"c{i}"

def emit (q : Context) (name : Name) (premises : Array Pair) (body : Expr) : CoreM Unit := do
  let mut type := mkConst ``False
  let mut value := body
  for i in [0:premises.size] do
    let j := premises.size - 1 - i
    let t := atom q j premises[j]!
    type := mkForall `h .default t type
    value := mkLambda `h .default t value
  let frame := mkApp2 (mkConst ``Frame) q.width q.cap
  addDecl (.thmDecl {
    name := name
    levelParams := []
    type := mkForall `f .default frame type
    value := mkLambda `f .default frame value })

def initial (q : Context) (i : Nat) (xs : Array Nat) : CoreM (Array Pair) := do
  unless xs.size == 3 || xs.size == 4 do throwError "expected three or four coordinates"
  let mut ps := #[]
  let mut factors := #[]
  for j in [0:3] do
    let a := xs[j]!
    let b := xs[(j+1) % xs.size]!
    let g := a.gcd b
    let e := (a / g,b / g)
    if e.1 == 1 then
      factors := factors.push (some e.2)
    else
      factors := factors.push none
      ps := ps.push e
  let n := if xs.size == 3 then ``Frame.cycle else ``Frame.four
  let mut term := field q n ps.size
  for x in xs do term := mkApp term (mkRawNatLit x)
  term := mkApp term checked
  let mut remaining := ps.size
  for x in factors do
    match x with
    | some b => term := mkApp term (mkApp2 (field q ``Frame.one ps.size) (mkRawNatLit b) checked)
    | none =>
      remaining := remaining - 1
      term := mkApp term (mkBVar remaining)
  emit q (rowName i) ps term
  return ps

def derive (q : Context) (rows : Array (Array Pair)) (xs : Array Nat) : CoreM (Array Pair) := do
  let n := xs[1]!
  let mut ps := #[]
  let mut known : Std.HashMap Pair Nat := {}
  for i in [0:n] do
    let p : Pair := (xs[2+2*i]!,xs[3+2*i]!)
    ps := ps.push p
    known := known.insert p i
  let mut lets : Array (Expr × Expr) := #[]
  for k in [2+2*n:xs.size] do
    let ref := xs[k]!
    unless 1 ≤ ref && ref < rows.size do throwError "invalid proof reference {ref}"
    let last := k+1 == xs.size
    let depth := n + lets.size
    let inner := if last then depth else depth + 1
    let mut term := mkApp (mkConst (rowName ref)) (mkBVar inner)
    let mut need := none
    for p in rows[ref]! do
      if let some j := known[p]? then
        term := mkApp term (mkBVar (inner-1-j))
      else
        if let some r := need then
          unless r == p do throwError "not a unit step"
        need := some p
        term := mkApp term (mkBVar 0)
    if last then
      unless need.isNone do throwError "not a contradiction"
      for j in [0:lets.size] do
        let (t,v) := lets[lets.size-1-j]!
        term := mkLet `z t v term
      emit q (rowName rows.size) ps term
      return ps
    let some p := need | throwError "missing unit"
    let val := mkApp3 (field q ``Frame.rev depth) (mkRawNatLit p.1) (mkRawNatLit p.2)
      (mkLambda `h .default (atom q depth p) term)
    let flip := (p.2,p.1)
    lets := lets.push (atom q depth flip,val)
    known := known.insert flip depth
  throwError "missing contradiction"

def replay (B K : Nat) (text : String) : CoreM Unit := do
  let q : Context := ⟨mkRawNatLit B,mkRawNatLit K⟩
  let mut rows : Array (Array Pair) := #[#[]]
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let xs ← (line.splitOn " ").toArray.mapM fun w => do
      let some i := w.toNat? | throwError "expected a number"
      pure i
    let row ← if xs[0]! == 0 then derive q rows xs else initial q rows.size xs
    rows := rows.push row
  unless rows.size > 1 && rows.back!.isEmpty do throwError "no final contradiction"
  emit q `Erdos195.Multiplier.noFrame #[] (mkApp (mkConst (rowName (rows.size-1))) (mkBVar 0))

end Erdos195.Multiplier.Replay
