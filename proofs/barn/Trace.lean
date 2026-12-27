import Bounty

open Bounty

private def unit : Nat := 1_000_000
private def baseTime : Nat := 1_800_000_000
private def ts (d : Nat) : Nat := baseTime + d * day

private structure TraceState where
  sys : System
  alice : Nat
  bob : Nat

private def updateSys (st : TraceState) (f : System → System) : TraceState :=
  { st with sys := f st.sys }

private def claimAll (st : TraceState) : TraceState :=
  let s1 := sysClaim st.sys 0
  let da := s1.totalClaimed - st.sys.totalClaimed
  let s2 := sysClaim s1 1
  let db := s2.totalClaimed - s1.totalClaimed
  { sys := s2, alice := st.alice + da, bob := st.bob + db }

private def formatLine (step : String) (st : TraceState) : String :=
  let b := st.sys.barn
  let vault := b.totalRewards - st.sys.totalClaimed
  s!"BARN_TRACE step={step} alice={st.alice} bob={st.bob} vault={vault} budget={b.stream.budget} released={b.stream.released} acc={b.accPerShare} carry={b.carry}"

def main : IO Unit := do
  let s0 : TraceState := { sys := initialSystem, alice := 0, bob := 0 }
  let s0 := updateSys s0 (fun s =>
    let s := sysAdvance s (ts 120)
    let s := sysOpenPosition (sysOpenPosition s)
    let s := sysStake s 0 unit
    let s := sysStake s 1 (2 * unit)
    let s := sysCreditFee s (2 * 700_000_000)
    sysUnstake s 1 (2 * unit))
  let s1 := claimAll s0
  IO.println (formatLine "day120" s1)

  let s2 := updateSys s1 (fun s =>
    let s := sysAdvance s (ts 123)
    let s := sysStake s 1 unit
    sysCreditFee s (2 * 700_000_000))
  let s2 := claimAll s2
  IO.println (formatLine "day123" s2)

  let s3 := updateSys s2 (fun s => sysAdvance s (ts 130))
  let s3 := claimAll s3
  IO.println (formatLine "day130" s3)

  let s4 := updateSys s3 (fun s =>
    let s := sysStake s 1 unit
    let s := sysCreditFee s (2 * 250_000_000)
    sysAdvance s (ts 137))
  let s4 := claimAll s4
  IO.println (formatLine "day137" s4)

  let s5 := updateSys s4 (fun s =>
    let s := sysUnstake s 0 unit
    sysUnstake s 1 (2 * unit))
  let s5 := claimAll s5
  IO.println (formatLine "exit" s5)

  let s6 := claimAll s5
  IO.println (formatLine "repeat" s6)
