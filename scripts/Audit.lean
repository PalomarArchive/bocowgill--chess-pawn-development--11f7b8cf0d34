module

import Solution
import all ChessPerfectPlay.Chess5154.Contact
import all ChessPerfectPlay.Chess5154.Deadline
import all ChessPerfectPlay.Chess5154.Frozen
import all ChessPerfectPlay.Chess5154.Key
import all ChessPerfectPlay.Chess5154.Line
import all ChessPerfectPlay.Chess5154.Mask
import all ChessPerfectPlay.Chess5154.Mirror
import all ChessPerfectPlay.Chess5154.MirrorMoves
import all ChessPerfectPlay.Chess5154.MirrorPlay
import all ChessPerfectPlay.Chess5154.Moves
import all ChessPerfectPlay.Chess5154.Opening
import all ChessPerfectPlay.Chess5154.Optimal
import all ChessPerfectPlay.Chess5154.Play
import all ChessPerfectPlay.Chess5154.Policy
import all ChessPerfectPlay.Chess5154.Prefix
import all ChessPerfectPlay.Chess5154.Progress
import all ChessPerfectPlay.Chess5154.Recall
import all ChessPerfectPlay.Chess5154.Reduction
import all ChessPerfectPlay.Chess5154.Replies
import all ChessPerfectPlay.Chess5154.Reset
import all ChessPerfectPlay.Chess5154.Sanctuary
import all ChessPerfectPlay.Chess5154.Score
import all ChessPerfectPlay.Chess5154.Search
import all ChessPerfectPlay.Chess5154.Shelter
import all ChessPerfectPlay.Chess5154.Spacing
import all ChessPerfectPlay.Chess5154.Table
import all ChessPerfectPlay.Chess5154.Tempo
import all ChessPerfectPlay.Chess5154.Threat
import all ChessPerfectPlay.Chess5154.Uniform
import all ChessPerfectPlay.StrategyTransfer.Capacity
import all ChessPerfectPlay.StrategyTransfer.Cooperation
import all ChessPerfectPlay.StrategyTransfer.Degree
import all ChessPerfectPlay.StrategyTransfer.FileBook
import all ChessPerfectPlay.StrategyTransfer.FileMenu
import all ChessPerfectPlay.StrategyTransfer.HelpMate
import all ChessPerfectPlay.StrategyTransfer.Hop
import all ChessPerfectPlay.StrategyTransfer.JoinMiddle
import all ChessPerfectPlay.StrategyTransfer.Menus
import all ChessPerfectPlay.StrategyTransfer.PawnPublication
import all ChessPerfectPlay.StrategyTransfer.PawnStatements
import all ChessPerfectPlay.StrategyTransfer.PawnTheorem
import all ChessPerfectPlay.StrategyTransfer.Pawns
import all ChessPerfectPlay.StrategyTransfer.Penalty
import all ChessPerfectPlay.StrategyTransfer.RankMove
import all ChessPerfectPlay.StrategyTransfer.Ranks
import all ChessPerfectPlay.StrategyTransfer.Schedule

open Lean in
run_cmd do
  let env ← getEnv
  let mut mods := 0
  let mut count := 0
  let mut proofs := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`ChessPerfectPlay).isPrefixOf mod then continue
    mods := mods + 1
    for entry in data.constants do
      let some decl := env.find? entry.name | throwError "Missing declaration {entry.name}"
      count := count + 1
      if let .axiomInfo _ := decl then throwError "New axiom {decl.name}"
      let deps ← collectAxioms decl.name
      for ax in deps do
        unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "Unexpected axiom {ax} for {decl.name}"
        unless used.contains ax do used := used.push ax
      if let .thmInfo _ := decl then proofs := proofs + 1
  unless mods == 46 && proofs > 0 do throwError "Audit scope failure"
  IO.println s!"PASS {mods} modules, {count} constants including {proofs} theorem constants, dependencies {used}"

#print axioms Chess.PawnDevelopment.reachable_boards
#print axioms Chess.PawnDevelopment.menu_dichotomy
#print axioms Chess.PawnDevelopment.eight_pawn_policy
#print axioms Chess.PawnDevelopment.general_count
#print axioms Chess.PawnDevelopment.full_nonloss_count
#print axioms Chess.PawnDevelopment.abstract_ceiling_sharp
#print axioms Chess.PawnDevelopment.abstract_menu_characterization
