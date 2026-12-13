import Speedrun.PadMotion

open Speedrun.Selector Speedrun.Warps.Skid.PadMotion

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a local PRG path")
  let prg ← IO.FS.readBinFile path
  if prg.size != 32768 then throw (IO.userError "invalid PRG size")
  let rom : ROM := fun pc ↦ prg[pc-32768]!.toNat
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some [pad,mask,state,face,prev,v,hot,timer,skip,old,x,w,f,saved] :=
      (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"invalid observation {line}")
    let ram : RAM := fun j ↦ BitVec.ofNat 8 (match j with
      | 0x6fc => pad | 0x490 => mask | 0x1d => state | 0x33 => face | 13 => prev
      | 0x57 => v/256 | 0x700 => old | 0x705 => v%256 | 0x703 => hot | 0x783 => timer
      | 0x70b => skip
      | 14 => 8 | 0x45 | 0x74e | 0x754 | 0x6d | 0xb5 => 1
      | 0x86 => 244 | 0x400 => 240 | 0xce => 144 | 0x755 => 128
      | 0x71a => 1 | 0x71b => 2 | 0x71c => 85 | 0x71d => 84
      | _ => 0)
    let cpu : CPU := ⟨ram,0,0,false,false,false⟩
    -- Braking from a reset may give a negative signed speed.
    let speed : Int := if w < 32768 then w else (w : Int) - 65536
    let test := fun force cache ↦ play rom cpu cpu cpu cpu cpu cpu 0 (fun m _ ↦
      decide (coord m = (x:Int) ∧ (velocity m).units = force ∧
        (m 0x33).toNat = f ∧ (m 0x700).toNat = cache))
    let active := play rom cpu cpu cpu cpu cpu cpu 0 (fun _ _ ↦ true)
    IO.println s!"{active} {test speed saved} {test (speed+1) saved} {test speed ((saved+1)%256)}"
