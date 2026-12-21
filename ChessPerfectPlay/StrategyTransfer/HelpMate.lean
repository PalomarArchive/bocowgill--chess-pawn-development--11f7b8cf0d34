module

public import ChessPerfectPlay.StrategyTransfer.Cooperation

@[expose] public section

/-! # One common mate from the two possible sides of the knight wait -/

namespace Chess.Transfer.Ranks
open Mirror
variable {p q : Position} {b : Board} {i : Bool}

theorem transfer_dead (h : SamePosition p q) (dead : IsDeadPosition q) :
    IsDeadPosition p := by
  intro r path
  induction path using Relation.ReflTransGen.head_induction_on generalizing q with
  | refl => exact fun m ↦ dead _ .refl (h.mate.mp m)
  | @head u v e _ ih =>
    obtain ⟨m,leg,rfl⟩ := e
    have k := h.follow leg
    exact ih k.2.1 (fun s chain ↦ dead _ (chain.head ⟨_,k.1,rfl⟩))

def central (b : Board) : Game := ⟨⟨b,.white,.initial,none,0⟩,[]⟩

def finish : List Ply :=
  [⟨⟨6,3⟩,⟨5,4⟩,none⟩,⟨⟨4,7⟩,⟨5,6⟩,none⟩,⟨⟨3,0⟩,⟨7,4⟩,none⟩,
   ⟨⟨5,6⟩,⟨6,6⟩,none⟩,⟨⟨7,4⟩,⟨6,5⟩,none⟩]

theorem script (i : Bool) :
    Line.mateLine (central (waiting doneP i)) finish ∧
    Line.mateLine (central (lead doneP i)) finish := by
  cases i <;> decide +kernel

def Low (b : Board) := ∀ u, b u = some ⟨.white,.pawn⟩ → u.rank.val ≤ 3

theorem Stage.normalize (k : Stage b p) (low : Low b) :
    SamePosition p (central b).current := by
  refine ⟨congrFun k.army,k.turn,k.rights,?_⟩
  intro m
  constructor
  · rintro ⟨⟨⟨t,on,color,_,_,_,_⟩,_⟩,v,hv,kind,a,y,_⟩
    cases Option.some.inj (on.symm.trans hv)
    rw [k.turn] at color
    have src : b m.src = some ⟨.white,.pawn⟩ := by
      rw [k.army] at on
      rw [on]
      cases t
      simp only at kind color
      subst_vars
      rfl
    have le := low _ src
    have dst := k.ep _ y
    simp only [PawnAttacks,color,dst] at a
    omega
  rintro ⟨_,_,_,_,_,absent,_⟩
  contradiction

theorem wait_live (k : Stage (waiting doneP i) p) : ¬IsDeadPosition p := by
  have lo : Low (waiting doneP i) := by
    intro u h
    unfold waiting coat at h
    split_ifs at h <;> first | contradiction | exact pawns h
  intro d
  exact Line.mateLine.not_dead (script i).1 (transfer_dead (k.normalize lo).symm d)

theorem lead_live (k : Stage (lead doneP i) p) : ¬IsDeadPosition p := by
  have lo : Low (lead doneP i) := by
    intro u h
    cases i with
    | false => rw [zero_lead] at h; exact pawns h
    | true =>
      rw [place] at h
      split_ifs at h <;> first | contradiction | exact pawns h
  intro d
  exact Line.mateLine.not_dead (script i).2 (transfer_dead (k.normalize lo).symm d)

end Chess.Transfer.Ranks
