module

public import ChessPerfectPlay.StrategyTransfer.Ranks

@[expose] public section

/-! # The three permitted forward moves on a file remain legal -/

namespace Chess.Transfer.Ranks
open Mirror
variable {x y : Pattern} {p : Position} {c : Color} {f : BoardIndex} {i : Fin 3}

def diagram (x y : Pattern) : Position := ⟨field x y,.white,.initial,none,0⟩

structure Fit (x y : Pattern) (p : Position) : Prop where
  army : p.board = field x y
  turn : p.turn = .white
  rights : p.castlingRights = .initial
  zero : p.halfmoveClock = 0
  ep : ∀ u, p.enPassantTarget = some u → u.rank = 5

theorem fits (x y : Pattern) : Fit x y (diagram x y) :=
  ⟨rfl,rfl,rfl,rfl,fun _ e ↦ by contradiction⟩

theorem starts : Fit home home initialPosition :=
  ⟨base,rfl,rfl,rfl,fun _ e ↦ by contradiction⟩

theorem Fit.same (h : Fit x y p) : SamePosition p (diagram x y) := by
  refine ⟨congrFun h.army,h.turn,h.rights,?_⟩
  intro m
  constructor
  · rintro ⟨⟨⟨t,on,color,_,_,_,_⟩,_⟩,v,hv,k,a,b,_⟩
    cases Option.some.inj (on.symm.trans hv)
    have src : p.board m.src = some ⟨.white,.pawn⟩ := by
      rw [on]
      rw [h.turn] at color
      cases t
      simp only at k color
      subst_vars
      rfl
    rw [h.army] at src
    have le := pawns src
    have dst := h.ep _ b
    rw [h.turn] at color
    simp only [PawnAttacks,color,dst] at a
    omega
  rintro ⟨_,_,_,_,_,absent,_⟩
  contradiction

theorem Fit.score (h : Fit x y p) : Threat c p ↔ Threat c (diagram x y) :=
  ⟨fun w ↦ w.lower h.same h.zero.ge,fun w ↦ w.lower h.same.symm h.zero.le⟩

def move (f : BoardIndex) (j i : Fin 3) : Ply := ⟨⟨f,coord j⟩,⟨f,coord i⟩,none⟩

theorem advance (h : x f < i) :
    IsPawnAdvance (field x y) .white ⟨f,coord (x f)⟩ ⟨f,coord i⟩ ∨
    IsPawnDoubleAdvance (field x y) .white ⟨f,coord (x f)⟩ ⟨f,coord i⟩ := by
  by_cases one : (x f).val + 1 = i.val
  · exact .inl ⟨rfl,open_sq _ _ h.ne,congrArg (· + 1) one⟩
  have a : x f = 0 := by omega
  have b : i = 2 := by omega
  refine .inr ⟨rfl,open_sq _ _ h.ne,?_,by rw [a,b]; exact ⟨rfl,rfl⟩⟩
  intro u on
  rw [a,b] at on
  have eq : u = ⟨f,coord 1⟩ := by
    rcases u with ⟨v,w⟩
    simp [OnOpenSegment,coord,StrictlyBetween] at on
    rcases on with ⟨rfl,_,_⟩ | ⟨_,_,⟨lo,hi⟩,_⟩
    · exact congrArg (fun k ↦ Square.mk _ k) (Fin.ext (by simp [coord]; omega))
    exact (lt_asymm lo hi).elim
  rw [eq]
  exact open_sq _ _ (by omega)

theorem effect (k : Fit x y p) (h : x f < i) :
    applyBoard p (move f (x f) i) = field (put x f i) y := by
  let m := move f (x f) i
  have src : p.board m.src = some ⟨.white,.pawn⟩ := by rw [k.army]; exact row ..
  have ep : ¬IsEnPassant p ⟨.white,.pawn⟩ m := by
    rintro ⟨_,⟨e,_⟩,_⟩
    change Nat.dist f.val f.val = 1 at e
    simp at e
  change applyBoard p m = _
  unfold applyBoard
  rw [src]
  funext s
  have no : castleSide? ⟨.white,.pawn⟩ m = none := rfl
  simp only [no,ep,false_and,ite_false]
  by_cases dest : s = m.dst
  · rw [ite_eq_left dest,dest]
    have same : put x f i f = i := ite_eq_left rfl
    have t := row (put x f i) y f
    rw [same] at t
    exact t.symm
  rw [ite_eq_right dest]
  by_cases back : s = m.src
  · rw [ite_eq_left back,back]
    exact (open_sq _ _ (by simp [put,h.ne'] : put x f i f ≠ x f)).symm
  rw [ite_eq_right back,k.army]
  have eq : (s.rank.val = (x s.file).val+1) ↔ (s.rank.val = (put x f i s.file).val+1) := by
    rcases s with ⟨a,b⟩
    change b.val = (x a).val+1 ↔ b.val = (put x f i a).val+1
    by_cases atFile : a = f
    · subst a
      simp only [put]
      exact iff_of_false (fun e ↦ back (congrArg (Square.mk f) (Fin.ext e)))
        (fun e ↦ dest (congrArg (Square.mk f) (Fin.ext e)))
    simp [put,atFile]
  unfold field
  simp only [eq]

theorem step (k : Fit x y p) (h : x f < i) :
    IsLegalPly p (move f (x f) i) ∧
    Fit y (put x f i) (pos (applyPly p (move f (x f) i))) := by
  let m := move f (x f) i
  have src : p.board m.src = some ⟨.white,.pawn⟩ := by rw [k.army]; exact row ..
  have dst : p.board m.dst = none := by rw [k.army]; exact open_sq _ _ h.ne
  constructor
  · refine ⟨⟨⟨.white,.pawn⟩,src,k.turn.symm,?_,?_,?_,?_⟩,?_⟩
    · intro eq
      have v := congrArg (fun s ↦ s.rank.val) eq
      simp only [move,coord] at v
      omega
    · change DestinationAllowed p m
      unfold DestinationAllowed
      rw [dst]
      trivial
    · have far : coord i ≠ 7 := by fin_cases i <;> decide
      simp [ValidPromotion,move,far]
    · change IsPawnAdvance p.board .white m.src m.dst ∨
        IsPawnDoubleAdvance p.board .white m.src m.dst ∨ _
      rw [k.army]
      exact (advance h).imp_right Or.inl
    rw [effect k h,k.turn]
    exact secure _ _
  constructor
  · change board (applyBoard p m) = _
    rw [show applyBoard p m = _ from effect k h,flip]
  · change p.turn.other.other = .white
    rw [k.turn]
    rfl
  · change Mirror.rights (nextCastlingRights p m) = _
    simp [nextCastlingRights,src,dst,k.rights]
    rfl
  · exact clock_zero (Or.inl ⟨_,src,rfl⟩)
  intro s e
  change (nextEnPassantTarget p m).map Mirror.sq = some s at e
  unfold nextEnPassantTarget at e
  simp only [src] at e
  split_ifs at e
  · cases e; rfl
  contradiction

end Chess.Transfer.Ranks
