module

public import ChessPerfectPlay.StrategyTransfer.RankMove

@[expose] public section

/-!
# A proof that no pawn deployment is dead

The witness uses no optimality. Advance to the central ranks and
use a knight to wait when one side gets there early. Even while
that knight is out a short cooperative mate remains possible.
-/

namespace Chess.Transfer.Ranks
open Mirror

variable {p q : Position} {x y : Pattern} {i : Bool}

theorem reverse_path (r : Relation.ReflTransGen Position.Next p q) :
    Relation.ReflTransGen Position.Next (pos p) (pos q) := by
  induction r with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨m,l,rfl⟩ := e
    exact ih.tail ⟨_,Mirror.legal.mpr l,(Mirror.next ..).symm⟩

theorem live_of_mirror (h : ¬IsDeadPosition (pos p)) : ¬IsDeadPosition p := by
  intro d
  apply h
  intro r path mate
  have k := reverse_path path
  rw [pos_pos] at k
  exact d _ k (Mirror.mate.mpr mate)

def doneP : Pattern := fun _ ↦ 2
def a3 : Square := ⟨0,2⟩
def b1 : Square := ⟨1,0⟩
def a6 := Mirror.sq a3
def b8 := Mirror.sq b1

def coat (i : Bool) (b : Board) : Board := fun s ↦
  if i ∧ s = b8 then none
  else if i ∧ s = a6 then some ⟨.black,.knight⟩ else b s

def waiting (x : Pattern) (i : Bool) := coat i (field x doneP)
def lead (x : Pattern) (i : Bool) := board (waiting x i)

theorem zero_coat (x : Pattern) : waiting x false = field x doneP := rfl
theorem zero_lead (x : Pattern) : lead x false = field doneP x := flip x doneP

theorem place (x : Pattern) (s : Square) :
    lead x true s = if s = b1 then none
      else if s = a3 then some ⟨.white,.knight⟩ else field doneP x s := by
  rw [←flip x doneP]
  have inj {t : Square} : Mirror.sq s = Mirror.sq t ↔ s = t :=
    (show Function.Involutive Mirror.sq from Mirror.sq_sq).injective.eq_iff
  unfold lead waiting board coat a6 b8
  simp only [true_and,inj]
  split_ifs <;> rfl

theorem blocked {s u : Square} {v : Piece} {b : Board}
    (on : field x y s = some v) (c : v.color = .black)
    (kg : field x y u = some ⟨.white,.king⟩) (hit : PieceAttacks b v s u) : False := by
  rw [king kg] at hit
  rcases profile on c with ⟨h,rfl⟩|⟨h,t⟩
  · rcases s with ⟨a,d⟩
    change d.val = 7 at h
    have e : d = 7 := Fin.ext h
    subst d
    fin_cases a <;>
      simp [initialBackRankPiece,PieceAttacks,kingHome,fileDistance,rankDistance,Nat.dist] at hit
  change v.color = .black at c
  simp [PieceAttacks,t,c,kingHome,PawnAttacks] at hit
  omega

theorem safe_back (x : Pattern) (i : Bool) : ¬InCheck (waiting x i) .white := by
  rintro ⟨u,k,s,v,on,c,hit⟩
  have kg : field x doneP u = some ⟨.white,.king⟩ := by
    unfold waiting coat at k
    split_ifs at k <;> first | contradiction | exact k
  unfold waiting coat at on
  split_ifs at on
  · rename_i _ yes
    cases Option.some.inj on
    rw [yes.2,king kg] at hit
    exact (by decide : ¬((fileDistance a6 (kingHome .white) = 1 ∧
      rankDistance a6 (kingHome .white) = 2) ∨ (fileDistance a6 (kingHome .white) = 2 ∧
      rankDistance a6 (kingHome .white) = 1))) hit
  exact blocked on c kg hit

theorem safe_front (x : Pattern) (i : Bool) : ¬InCheck (lead x i) .white := by
  cases i with
  | false => rw [zero_lead]; exact secure _ _
  | true =>
    rintro ⟨u,k,s,v,on,c,hit⟩
    rw [place] at k on
    have kg : field doneP x u = some ⟨.white,.king⟩ := by
      split_ifs at k <;> first | contradiction | exact k
    split_ifs at on
    · cases Option.some.inj on
      contradiction
    exact blocked on c kg hit

structure Stage (b : Board) (p : Position) : Prop where
  army : p.board = b
  turn : p.turn = .white
  rights : p.castlingRights = .initial
  ep : ∀ u, p.enPassantTarget = some u → u.rank = 5

theorem Fit.stage (h : Fit x y p) : Stage (field x y) p :=
  ⟨h.army,h.turn,h.rights,h.ep⟩

variable {b : Board} {m : Ply}

theorem reset_stage (t : p.turn = .white) (r : p.castlingRights = .initial)
    {v : Piece} (src : p.board m.src = some v) (dst : p.board m.dst = none)
    (white : v.color = .white) (kind : v.kind = .knight ∨ v.kind = .pawn)
    (e : applyBoard p m = b) : Stage (board b) (pos (applyPly p m)) := by
  constructor
  · exact congrArg board e
  · change p.turn.other.other = .white; rw [t]; rfl
  · change rights (nextCastlingRights p m) = _
    rcases kind with k|k <;> simp [nextCastlingRights,src,dst,r,k] <;> rfl
  intro s eq
  change (nextEnPassantTarget p m).map Mirror.sq = some s at eq
  unfold nextEnPassantTarget at eq
  simp only [src,white] at eq
  split_ifs at eq
  · cases eq; rfl
  contradiction

end Chess.Transfer.Ranks
