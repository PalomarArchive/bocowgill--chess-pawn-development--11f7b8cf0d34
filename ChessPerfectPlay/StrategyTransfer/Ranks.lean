module

public import ChessPerfectPlay.Chess5154.Prefix

@[expose] public section

/-!
# Uncaptured armies with only forward pawn movements

Each file has one White pawn on rank 2, 3 or 4, one Black pawn on
rank 7, 6 or 5, and both original back-rank men. A single formula
works for every file and every setup, including the initial board.
-/

namespace Chess.Transfer.Ranks
open Mirror

abbrev Pattern := BoardIndex → Fin 3

def coord (i : Fin 3) : BoardIndex := ⟨i.val+1,by omega⟩
def put (x : Pattern) (f : BoardIndex) (i : Fin 3) : Pattern :=
  fun j ↦ if j = f then i else x j

def field (x y : Pattern) (s : Square) : Option Piece :=
  if s.rank.val = 0 then some (initialBackRankPiece .white s.file)
  else if s.rank.val = 7 then some (initialBackRankPiece .black s.file)
  else if s.rank.val = (x s.file).val+1 then some ⟨.white,.pawn⟩
  else if s.rank.val + (y s.file).val = 6 then some ⟨.black,.pawn⟩
  else none

variable {x y : Pattern} {u : Square} {f : BoardIndex} {v : Piece}

theorem flip (x y : Pattern) : board (field x y) = field y x := by
  funext s
  have hs := s.rank.isLt
  unfold board field
  split_ifs <;> first | rfl | (simp only [Mirror.sq,Mirror.rank] at *; omega)

theorem king (h : field x y u = some ⟨.white,.king⟩) : u = kingHome .white := by
  unfold field at h
  split_ifs at h <;> try contradiction
  rename_i k
  rcases u with ⟨a,b⟩
  change b.val = 0 at k
  have e : b = 0 := Fin.ext k
  subst b
  fin_cases a <;> first | rfl | contradiction
  · cases Option.some.inj h

theorem profile (h : field x y u = some v) (c : v.color = .black) :
    (u.rank.val = 7 ∧ v = initialBackRankPiece .black u.file) ∨
      (4 ≤ u.rank.val ∧ v.kind = .pawn) := by
  unfold field at h
  split_ifs at h
  · cases Option.some.inj h
    contradiction
  · exact .inl ⟨by assumption,(Option.some.inj h).symm⟩
  · cases Option.some.inj h
    contradiction
  · cases Option.some.inj h
    exact .inr ⟨by omega,rfl⟩

theorem secure (x y : Pattern) : ¬InCheck (field x y) .white := by
  rintro ⟨u,on,w,v,atw,b,hit⟩
  rw [king on] at hit
  rcases profile atw b with ⟨h,rfl⟩|⟨h,t⟩
  · rcases w with ⟨a,d⟩
    change d.val = 7 at h
    have e : d = 7 := Fin.ext h
    subst d
    fin_cases a <;>
      simp [initialBackRankPiece,PieceAttacks,kingHome,fileDistance,rankDistance,Nat.dist] at hit
  change v.color = .black at b
  simp [PieceAttacks,t,b,kingHome,PawnAttacks] at hit
  omega

theorem row (x y : Pattern) (f : BoardIndex) :
    field x y ⟨f,coord (x f)⟩ = some ⟨.white,.pawn⟩ := by
  unfold field
  rw [ite_eq_right,ite_eq_right,ite_eq_left] <;> first | rfl | (simp only [coord]; omega)

theorem open_sq (x y : Pattern) {i : Fin 3} (e : x f ≠ i) :
    field x y ⟨f,coord i⟩ = none := by
  unfold field
  split_ifs <;> first | rfl | (simp only [coord] at *; omega)

theorem pawns (h : field x y u = some ⟨.white,.pawn⟩) : u.rank.val ≤ 3 := by
  unfold field at h
  split_ifs at h <;> try first | contradiction | omega
  all_goals simp [initialBackRankPiece] at h

theorem determined {z w : Pattern} (e : field x y = field z w) : x = z ∧ y = w := by
  have first {a b c d : Pattern} (eq : field a b = field c d) : a = c := by
    funext i
    by_contra k
    have two := row a b i
    rw [eq,open_sq c d (Ne.symm k)] at two
    contradiction
  exact ⟨first e,first (b:=x) (d:=z) (by rw [←flip x y,←flip z w,e])⟩

def home : Pattern := fun _ ↦ 0

theorem base : initialBoard = field home home := by
  funext s
  rcases s with ⟨f,r⟩
  fin_cases r <;> rfl

end Chess.Transfer.Ranks
