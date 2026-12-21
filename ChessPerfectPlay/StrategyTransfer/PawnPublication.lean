module

public import ChessPerfectPlay.StrategyTransfer.PawnStatements

@[expose] public section

namespace Chess.PawnDevelopment

open Finset StrategyTransfer.Matrix
open Chess.Transfer

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem white_eq (f : ι ↪ BoardIndex) (X : Finset ι) (a : ι) :
    whitePush f X a = Ranks.push f X a := by
  by_cases h : a ∈ X <;> simp [whitePush, Ranks.push, Ranks.move, Ranks.lengthOf, h] <;> exact ⟨rfl,rfl⟩

omit [Fintype ι] in
private theorem black_eq (f : ι ↪ BoardIndex) (Y : Finset ι) (a : ι) :
    blackPush f Y a = Mirror.mv (Ranks.push f Y a) := by
  by_cases h : a ∈ Y <;> simp [blackPush, Ranks.push, Ranks.move, Ranks.lengthOf, h] <;> rfl

omit [Fintype ι] in
private theorem deployment_eq (f : ι ↪ BoardIndex) (X Y : Finset ι) (xs ys : List ι) :
    deployment f X Y xs ys = Ranks.line f X Y xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp [deployment, Ranks.line, white_eq, black_eq, ← ih ys]

private theorem run_eq (g : Game) (ms : List Ply) :
    ms.foldl Game.play g = Line.run g ms := by
  induction ms generalizing g with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, Line.run_cons, ih]

omit [Fintype ι] in
private theorem game_eq (f : ι ↪ BoardIndex) (xs ys : List ι) (X Y : Finset ι) :
    game f xs ys X Y = Ranks.entry f xs ys X Y := by
  rw [game, deployment_eq, run_eq, Ranks.entry]

private theorem order_eq {xs : List ι} : Order xs ↔ Ranks.Order xs :=
  ⟨fun h ↦ ⟨h.1,h.2⟩,fun h ↦ ⟨h.nodup,h.all⟩⟩

private theorem follows_eq (w b : Strategy) (g : Game) (ms : List Ply) :
    follows w b g ms ↔ Prefix.Follows w b g ms := by
  induction ms generalizing g with
  | nil => rfl
  | cons m ms ih =>
    change (_ ∧ _ ∧ follows w b (g.play m) ms) ↔
      (_ ∧ _ ∧ Prefix.Follows w b (g.play m) ms)
    rw [ih]

private theorem protect {f : ι ↪ BoardIndex} {X U : Finset ι} {pay : Outcome → Prop}
    (hU : U ≠ univ)
    (h : ∀ xs, Ranks.Order xs → ∀ b, IsLegalStrategy .black b →
      Ranks.Replies f X xs U b → ∃ o, ResultsIn (Ranks.plan f X xs) b Game.initial o ∧ pay o) :
    Protected f X U pay := by
  intro xs hx
  have hx' := order_eq.mp hx
  refine ⟨Ranks.plan f X xs,Ranks.legal _ _ _,?_,?_,?_,?_⟩
  · intro g m _ atIndex leg
    rw [deployment_eq] at atIndex
    exact Prefix.given atIndex leg
  · intro Y _ ys hy
    refine ⟨Ranks.plan f Y ys,Ranks.legal _ _ _,?_⟩
    rw [follows_eq, deployment_eq]
    exact Ranks.actual hx' (order_eq.mp hy)
  · have nonempty : ∃ a, a ∉ U := by
      by_contra! all
      exact hU (Finset.eq_univ_of_forall all)
    obtain ⟨a,ha⟩ := nonempty
    let Y := insert a U
    let ys := (univ : Finset ι).toList
    refine ⟨Ranks.plan f Y ys,Ranks.legal _ _ _,Y,⟨a,ha,rfl⟩,ys,order_eq.mpr Ranks.ordered,?_⟩
    rw [follows_eq, deployment_eq]
    exact Ranks.actual hx' Ranks.ordered
  · intro b legal reply
    obtain ⟨Y,hr,ys,hy,follow⟩ := reply
    rw [follows_eq, deployment_eq] at follow
    exact h xs hx' b legal ⟨Y,hr,ys,order_eq.mp hy,follow⟩

private theorem protected_imp {f : ι ↪ BoardIndex} {X U : Finset ι}
    {p q : Outcome → Prop} (h : Protected f X U p) (imp : ∀ o, p o → q o) :
    Protected f X U q := by
  intro xs hx
  obtain ⟨w,leg,book,each,existsB,win⟩ := h xs hx
  refine ⟨w,leg,book,each,existsB,fun b hb reply ↦ ?_⟩
  obtain ⟨o,res,ok⟩ := win b hb reply
  exact ⟨o,res,imp o ok⟩

theorem reachable_boards (f : ι ↪ BoardIndex) (xs ys : List ι)
    (hx : Order xs) (hy : Order ys) :
    (∀ X Y, Reachable (game f xs ys X Y) ∧
      (game f xs ys X Y).current.turn = .white ∧
      (game f xs ys X Y).current.halfmoveClock = 0) ∧
    Function.Injective (fun p : Finset ι × Finset ι ↦ (game f xs ys p.1 p.2).current.board) := by
  have hx' := order_eq.mp hx
  have hy' := order_eq.mp hy
  constructor
  · intro X Y
    rw [game_eq]
    have h := (Ranks.travel (f := f) (X := X) (Y := Y) hx' hy').2
    exact ⟨Ranks.reachable hx' hy',h.turn,h.zero⟩
  · intro p q eq
    apply Ranks.injective f
    change (game f xs ys p.1 p.2).current.board = (game f xs ys q.1 q.2).current.board at eq
    rw [game_eq,game_eq] at eq
    have a := (Ranks.travel (f := f) (X := p.1) (Y := p.2) hx' hy').2.army
    have b := (Ranks.travel (f := f) (X := q.1) (Y := q.2) hx' hy').2.army
    exact a.symm.trans (eq.trans b)

theorem menu_dichotomy (f : ι ↪ BoardIndex) (U : Finset ι) (hU : U ≠ univ) :
    Protected f U U (fun o ↦ o ≠ .win .black) ∨
      ∃ X, raise U X ∧ Protected f X U (fun o ↦ o = .win .white) := by
  rcases Ranks.either_way f U with safe | ⟨X,h,win⟩
  · exact .inl (protect hU safe)
  · exact .inr ⟨X,h,protect hU (fun xs hx b hb r ↦ ⟨_,win xs hx b hb r,rfl⟩)⟩

theorem eight_pawn_policy :
    ∃ X : Finset BoardIndex, (X = ∅ ∨ X.card = 1) ∧
      Protected (Function.Embedding.refl BoardIndex) X ∅ (fun o ↦ o ≠ .win .black) := by
  rcases menu_dichotomy (Function.Embedding.refl BoardIndex) ∅ (by decide) with h | ⟨X,r,h⟩
  · exact ⟨∅,.inl rfl,h⟩
  · refine ⟨X,.inr ?_,protected_imp h ?_⟩
    · obtain ⟨a,_,rfl⟩ := r
      simp
    · intro o ho
      subst o
      decide

theorem general_count (f : ι ↪ BoardIndex) (xs ys : List ι)
    (hx : Order xs) (hy : Order ys) :
    2 * count (fun X Y ↦ WinsFrom .black (game f xs ys X Y)) ≤
      4 ^ Fintype.card ι + (2 * Fintype.card ι).choose (Fintype.card ι) := by
  simp only [game_eq]
  exact Ranks.ceiling f (order_eq.mp hx) (order_eq.mp hy)

theorem full_nonloss_count (xs ys : List BoardIndex) (hx : Order xs) (hy : Order ys) :
    count (fun X Y ↦ WinsFrom .black (game (Function.Embedding.refl BoardIndex) xs ys X Y)) ≤ 39203 ∧
    26333 ≤ count (fun X Y ↦ AvoidsFrom .white (game (Function.Embedding.refl BoardIndex) xs ys X Y)) := by
  let f := Function.Embedding.refl BoardIndex
  let B : Cell BoardIndex → Prop := fun p ↦ WinsFrom .black (game f xs ys p.1 p.2)
  have upper := Ranks.eight (order_eq.mp hx) (order_eq.mp hy)
  have hB : count (fun X Y ↦ WinsFrom .black (game f xs ys X Y)) ≤ 39203 := by
    simp only [game_eq]
    exact upper
  refine ⟨hB,?_⟩
  have eq (X Y : Finset BoardIndex) : AvoidsFrom .white (game f xs ys X Y) ↔
      ¬WinsFrom .black (game f xs ys X Y) := by
    obtain ⟨reach,_,zero⟩ := (reachable_boards f xs ys hx hy).1 X Y
    rw [avoids_after_reset reach zero,wins_after_reset reach zero]
    rfl
  change 26333 ≤ count (fun X Y ↦ AvoidsFrom .white (game f xs ys X Y))
  have equivalence : (fun X Y ↦ AvoidsFrom .white (game f xs ys X Y)) =
      (fun X Y ↦ ¬WinsFrom .black (game f xs ys X Y)) :=
    funext fun X ↦ funext fun Y ↦ propext (eq X Y)
  rw [equivalence]
  have splitAll := split (ι := BoardIndex) (fun _ ↦ True) B
  simp only [true_and] at splitAll
  have total : (region (ι := BoardIndex) (fun _ ↦ True)).card = 65536 := by
    have uu : region (ι := BoardIndex) (fun _ ↦ True) = univ := by ext; simp
    rw [uu,card_univ,Fintype.card_prod,Fintype.card_finset]
    decide
  rw [total] at splitAll
  change count (fun X Y ↦ WinsFrom .black (game f xs ys X Y)) +
    count (fun X Y ↦ ¬WinsFrom .black (game f xs ys X Y)) = 65536 at splitAll
  change 26333 ≤ count (fun X Y ↦ ¬WinsFrom .black (game f xs ys X Y))
  omega

theorem abstract_ceiling_sharp (ι : Type u) [Fintype ι] [DecidableEq ι] :
    ∃ A B : Finset ι → Finset ι → Prop, Law raise A B ∧
      2 * count B = 4^(Fintype.card ι) + (2 * Fintype.card ι).choose (Fintype.card ι) := by
  exact sharp ι

theorem abstract_menu_characterization {T : Type u} (step : T → T → Prop)
    (menu : T → Prop) (irrefl : ∀ x, ¬step x x) :
    Secured step menu ↔ Cone step menu := by
  exact criterion irrefl

end Chess.PawnDevelopment
