import Std
namespace Spectrum.History.Counter

open Std.Sat
open Std.Tactic.BVDecide
namespace LocalCheck

theorem checked (p : Array LRAT.IntAction) (f : CNF Nat)
    (h : LRAT.check p f = true) : f.Unsat := LRAT.check_sound p f h

def parse (bytes : String) : Except String (CNF Nat) := do
  let head :: lines := bytes.trimAscii.toString.splitOn "\n" | throw "empty"
  let ["p", "cnf", varcount, clauses] := head.splitOn " " | throw "header"
  let some n := varcount.toNat? | throw "number of variables"
  let some m := clauses.toNat? | throw "number of clauses"
  if m ≠ lines.length then throw "size mismatch"
  let mut cnf := #[]
  for line in lines do
    let mut clause := []
    let "0" :: items := (line.splitOn " ").reverse | throw "unterminated clause"
    for tok in items do
      let some i := tok.toInt? | throw "literal"
      if i == 0 || i.natAbs > n then throw "bad variable"
      clause := (i.natAbs-1, decide (0 < i)) :: clause
    cnf := cnf.push clause
  return ⟨cnf⟩

def file (path : String) : IO Unit := do
  let f ← IO.ofExcept (parse (← IO.FS.readFile (path ++ ".cnf")))
  let p ← LRAT.loadLRATProof (path ++ ".lrat")
  if LRAT.check p f then
    IO.println s!"OK {f.clauses.size} {p.size}"
  else throw (IO.userError "LRAT failed")
end LocalCheck

end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.LocalCheck.checked

def main (args : List String) : IO Unit :=
  args.forM Spectrum.History.Counter.LocalCheck.file
