import Qpf
import CTree.Core.Utils
import CTree.Core.Index

/-!
# Choice trees

`CTree E B R` is the final coalgebra of `CTreeF E B R`, defined with the `codata` command of
QPFTypes. `observe` exposes one layer, `corec` builds a tree from a state machine, and `bisim`
proves two trees equal by a bisimulation: `=` is Rocq's `equ`.
-/

-- `codata` declares `CTree.CTree` inside `namespace CTree`
set_option linter.dupNamespace false

universe u w w'
namespace CTree
open Event (Effect Subeffect)

codata CTree (E B : Effect.{u}) ρ where
  | ret (r : ρ)
  | stuck
  | step (t : CTree E B ρ)
  | guard (t : CTree E B ρ)
  | vis (e : E.I) (k : E.O e → CTree E B ρ)
  | br (c : B.I) (k : B.O c → CTree E B ρ)

/-- One observable layer of a tree whose children have type `X`. -/
inductive CTreeF (E B : Effect.{u}) (R : Type u) (X : Type w) : Type (max u w) where
  | ret (r : R)
  | stuck
  | step (t : X)
  | guard (t : X)
  | vis (e : E.I) (k : E.O e → X)
  | br (c : B.I) (k : B.O c → X)

variable {E B : Effect.{u}} {R S T I : Type u}

namespace CTreeF
variable {X : Type w} {Y : Type w'}

def map {S : Type u} (f : R → S) (g : X → Y) : CTreeF E B R X → CTreeF E B S Y
  | .ret r => .ret (f r)
  | .stuck => .stuck
  | .step t => .step (g t)
  | .guard t => .guard (g t)
  | .vis e h => .vis e fun x => g (h x)
  | .br c h => .br c fun x => g (h x)

/-- Match one layer of constructors, using `r` only at their children. -/
inductive Matches (r : X → Y → Prop) : CTreeF E B R X → CTreeF E B R Y → Prop
  | ret (x : R) : Matches r (.ret x) (.ret x)
  | stuck : Matches r .stuck .stuck
  | step {a b} : r a b → Matches r (.step a) (.step b)
  | guard {a b} : r a b → Matches r (.guard a) (.guard b)
  | vis (e : E.I) {k : E.O e → X} {k' : E.O e → Y} :
      (∀ x, r (k x) (k' x)) → Matches r (.vis e k) (.vis e k')
  | br (c : B.I) {k : B.O c → X} {k' : B.O c → Y} :
      (∀ x, r (k x) (k' x)) → Matches r (.br c k) (.br c k')

theorem Matches.mono {r r' : X → Y → Prop} (h : ∀ a b, r a b → r' a b) {o : CTreeF E B R X}
    {o' : CTreeF E B R Y} (hm : Matches r o o') : Matches r' o o' := by
  cases hm with
  | ret x => exact .ret x
  | stuck => exact .stuck
  | step hr => exact .step (h _ _ hr)
  | guard hr => exact .guard (h _ _ hr)
  | vis e hr => exact .vis e fun x => h _ _ (hr x)
  | br c hr => exact .br c fun x => h _ _ (hr x)

theorem Matches.refl {r : X → X → Prop} (h : ∀ x, r x x) (o : CTreeF E B R X) : Matches r o o := by
  cases o with
  | ret x => exact .ret x
  | stuck => exact .stuck
  | step t => exact .step (h t)
  | guard t => exact .guard (h t)
  | vis e k => exact .vis e fun _ => h _
  | br c k => exact .br c fun _ => h _

end CTreeF

/-! ## The coalgebra structure -/

section Coalgebra
variable {X Y : Type u}

/-- The layer in the form that `codata` generates: `vis` and `br` take a dependent pair. -/
private def CTreeF.toBase : CTreeF E B R X → CTree.Base E B R X
  | .ret r => .ret r
  | .stuck => .stuck
  | .step t => .step t
  | .guard t => .guard t
  | .vis e k => .vis ⟨e, k⟩
  | .br c k => .br ⟨c, k⟩

private def CTreeF.ofBase : CTree.Base E B R X → CTreeF E B R X
  | .ret r => .ret r
  | .stuck => .stuck
  | .step t => .step t
  | .guard t => .guard t
  | .vis ⟨e, k⟩ => .vis e k
  | .br ⟨c, k⟩ => .br c k

private theorem CTreeF.ofBase_toBase (o : CTreeF E B R X) : ofBase (toBase o) = o := by
  cases o <;> rfl

private theorem CTreeF.toBase_ofBase (o : CTree.Base E B R X) : toBase (ofBase o) = o := by
  cases o <;> rfl

private theorem CTreeF.toBase_map (g : X → Y) (o : CTreeF E B R X) :
    toBase (map id g o) = MvFunctor.map (F := CTree.Base.Uncurried E B)
      (α := !![R].reverse ::: X) (β := !![R].reverse ::: Y) (TypeVec.id ::: g) (toBase o) := by
  cases o <;> rfl

/-- The outermost layer of a tree. -/
def CTree.observe (t : CTree E B R) : CTreeF E B R (CTree E B R) :=
  .ofBase (MvQPF.Cofix.dest (F := CTree.Base.Uncurried E B) (α := !![R].reverse) t)

/-- The tree with the given outermost layer. -/
def CTree.go (o : CTreeF E B R (CTree E B R)) : CTree E B R :=
  MvQPF.Cofix.mk (F := CTree.Base.Uncurried E B) (α := !![R].reverse) o.toBase

open CTree

@[simp] theorem observe_go (o : CTreeF E B R (CTree E B R)) : observe (go o) = o :=
  (congrArg CTreeF.ofBase (MvQPF.Cofix.dest_mk (F := CTree.Base.Uncurried E B)
    (α := !![R].reverse) o.toBase)).trans (CTreeF.ofBase_toBase o)

@[simp] theorem go_observe (t : CTree E B R) : go (observe t) = t :=
  (congrArg (MvQPF.Cofix.mk (F := CTree.Base.Uncurried E B) (α := !![R].reverse))
    (CTreeF.toBase_ofBase (MvQPF.Cofix.dest (F := CTree.Base.Uncurried E B)
      (α := !![R].reverse) t))).trans
    (MvQPF.Cofix.mk_dest (F := CTree.Base.Uncurried E B) (α := !![R].reverse) t)

theorem observe_inj {t u : CTree E B R} (h : observe t = observe u) : t = u := by
  rw [← go_observe t, ← go_observe u, h]

@[simp] theorem observe_ret (r : R) : observe (.ret r : CTree E B R) = .ret r :=
  observe_go (.ret r)
@[simp] theorem observe_stuck : observe (.stuck : CTree E B R) = .stuck := observe_go .stuck
@[simp] theorem observe_step (t : CTree E B R) : observe t.step = .step t := observe_go (.step t)
@[simp] theorem observe_guard (t : CTree E B R) : observe t.guard = .guard t :=
  observe_go (.guard t)
@[simp] theorem observe_vis (e : E.I) (k : E.O e → CTree E B R) :
    observe (.vis e k) = .vis e k := observe_go (.vis e k)
@[simp] theorem observe_br (c : B.I) (k : B.O c → CTree E B R) :
    observe (.br c k) = .br c k := observe_go (.br c k)

/-- The tree generated by the transition function `f` from the state `b`. -/
def CTree.corec {β : Type u} (f : β → CTreeF E B R β) (b : β) : CTree E B R :=
  MvQPF.Cofix.corec (F := CTree.Base.Uncurried E B) (α := !![R].reverse)
    (fun b => (f b).toBase) b

theorem observe_corec {β : Type u} (f : β → CTreeF E B R β) (b : β) :
    observe (corec f b) = (f b).map id (corec f) :=
  (congrArg CTreeF.ofBase ((MvQPF.Cofix.dest_corec (F := CTree.Base.Uncurried E B)
    (α := !![R].reverse) (fun b => (f b).toBase) b).trans
      (CTreeF.toBase_map (corec f) (f b)).symm)).trans (CTreeF.ofBase_toBase _)

/-- Two trees related by a bisimulation are equal. -/
theorem bisim (r : CTree E B R → CTree E B R → Prop)
    (h : ∀ t u, r t u → CTreeF.Matches r (observe t) (observe u)) : ∀ t u, r t u → t = u := by
  refine MvQPF.Cofix.bisim_rel (F := CTree.Base.Uncurried E B) (α := !![R].reverse) r ?_
  intro x y hxy
  have key : ∀ ox oy : CTreeF E B R (CTree E B R), CTreeF.Matches r ox oy →
      CTreeF.map id (Quot.mk r) ox = CTreeF.map id (Quot.mk r) oy := by
    intro ox oy hr
    cases hr with
    | ret | stuck => rfl
    | step h | guard h => simp only [CTreeF.map]; congr 1; exact Quot.sound h
    | vis e h | br c h => simp only [CTreeF.map]; congr 1; funext x; exact Quot.sound (h x)
  have md : ∀ z : CTree E B R, MvFunctor.map (F := CTree.Base.Uncurried E B)
      (α := !![R].reverse ::: CTree E B R) (TypeVec.id ::: Quot.mk r)
      (MvQPF.Cofix.dest (F := CTree.Base.Uncurried E B) (α := !![R].reverse) z)
      = CTreeF.toBase (CTreeF.map id (Quot.mk r) (observe z)) := fun z =>
    (congrArg _ (CTreeF.toBase_ofBase _).symm).trans
      (CTreeF.toBase_map (Quot.mk r) (observe z)).symm
  exact (md x).trans ((congrArg CTreeF.toBase (key _ _ (h x y hxy))).trans (md y).symm)

/-- Bisimulation up to equality. -/
theorem bisim' (r : CTree E B R → CTree E B R → Prop)
    (h : ∀ t u, r t u → CTreeF.Matches (fun a b => r a b ∨ a = b) (observe t) (observe u)) :
    ∀ t u, r t u → t = u := by
  intro t u htu
  refine bisim (fun a b => r a b ∨ a = b) ?_ t u (.inl htu)
  rintro a b (hab | rfl)
  · exact h a b hab
  · exact CTreeF.Matches.refl (fun _ => .inr rfl) _

/-- Corecursion that may stop and continue as an existing tree. -/
def CTree.corec' {β : Type u} (f : β → CTreeF E B R (CTree E B R ⊕ β)) (b : β) : CTree E B R :=
  corec (Sum.elim (fun t => (observe t).map id Sum.inl) f) (.inr b)

private theorem corec_inl {β : Type u} (f : β → CTreeF E B R (CTree E B R ⊕ β))
    (t : CTree E B R) : corec (Sum.elim (fun t => (observe t).map id Sum.inl) f) (.inl t) = t := by
  refine bisim (fun a b => a = corec (Sum.elim (fun t => (observe t).map id Sum.inl) f) (.inl b))
    ?_ _ _ rfl
  rintro _ b rfl
  rw [observe_corec]
  simp only [Sum.elim_inl]
  cases observe b with
  | ret x => exact .ret x
  | stuck => exact .stuck
  | step t => exact .step rfl
  | guard t => exact .guard rfl
  | vis e k => exact .vis e fun _ => rfl
  | br c k => exact .br c fun _ => rfl

theorem observe_corec' {β : Type u} (f : β → CTreeF E B R (CTree E B R ⊕ β)) (b : β) :
    observe (corec' f b) = (f b).map id (Sum.elim id (corec' f)) := by
  rw [corec', observe_corec]
  exact congrArg (CTreeF.map id · (f b)) (funext fun x => by
    cases x with
    | inl a => exact corec_inl f a
    | inr a => rfl)

-- from here on, trees are used through `observe`, `go`, `corec` and their equations only
attribute [irreducible] CTree.observe CTree.go CTree.corec

end Coalgebra

open CTree

/-! ## The monad -/

/-- Monadic composition: `bind t k` replaces each return `r` of `t` by `k r`. -/
def CTree.bind (t : CTree E B R) (k : R → CTree E B S) : CTree E B S :=
  corec' (fun t => match observe t with
    | .ret r => (observe (k r)).map id Sum.inl
    | .stuck => .stuck
    | .step t => .step (.inr t)
    | .guard t => .guard (.inr t)
    | .vis e h => .vis e fun x => .inr (h x)
    | .br c h => .br c fun x => .inr (h x)) t

private theorem observe_bind' (t : CTree E B R) (k : R → CTree E B S) :
    observe (CTree.bind t k) = match observe t with
      | .ret r => observe (k r)
      | .stuck => .stuck
      | .step t => .step (CTree.bind t k)
      | .guard t => .guard (CTree.bind t k)
      | .vis e h => .vis e fun x => CTree.bind (h x) k
      | .br c h => .br c fun x => CTree.bind (h x) k := by
  rw [CTree.bind, observe_corec']
  cases observe t with
  | ret r => simp only; cases observe (k r) <;> rfl
  | _ => rfl

private theorem bind_ret' (t : CTree E B R) : CTree.bind t .ret = t := by
  refine bisim (fun a b => a = CTree.bind b .ret) ?_ _ _ rfl
  rintro _ b rfl
  rw [observe_bind']
  cases observe b with
  | ret x => simp only [observe_ret]; exact .ret x
  | stuck => exact .stuck
  | step t => exact .step rfl
  | guard t => exact .guard rfl
  | vis e k => exact .vis e fun _ => rfl
  | br c k => exact .br c fun _ => rfl

private theorem bind_assoc' (t : CTree E B R) (k : R → CTree E B S) (h : S → CTree E B T) :
    CTree.bind (CTree.bind t k) h = CTree.bind t fun x => CTree.bind (k x) h := by
  refine bisim' (fun a b => ∃ t, a = CTree.bind (CTree.bind t k) h ∧
    b = CTree.bind t fun x => CTree.bind (k x) h) ?_ _ _ ⟨t, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rw [observe_bind', observe_bind', observe_bind']
  cases observe t with
  | ret x => simp only [← observe_bind']; exact CTreeF.Matches.refl (fun _ => .inr rfl) _
  | stuck => exact .stuck
  | step t => exact .step (.inl ⟨t, rfl, rfl⟩)
  | guard t => exact .guard (.inl ⟨t, rfl, rfl⟩)
  | vis e k => exact .vis e fun x => .inl ⟨k x, rfl, rfl⟩
  | br c k => exact .br c fun x => .inl ⟨k x, rfl, rfl⟩

instance : Monad (CTree.{u} E B) where
  pure := CTree.ret
  bind := CTree.bind

/-- Functorial map: `map f t = t >>= fun x => pure (f x)`. -/
def CTree.map (f : R → S) (t : CTree E B R) : CTree E B S := f <$> t

@[simp] theorem ret_eq_pure (r : R) : (CTree.ret r : CTree E B R) = pure r := rfl
@[simp] theorem bind_eq (t : CTree E B R) (k : R → CTree E B S) : CTree.bind t k = t >>= k := rfl
@[simp] theorem map_eq (f : R → S) (t : CTree E B R) : CTree.map f t = f <$> t := rfl

@[simp] theorem observe_pure (r : R) : (pure r : CTree E B R).observe = .ret r := observe_ret r

/-- Attach a continuation to each child of a layer. The caller supplies the layer for a return. -/
def CTreeF.bind (o : CTreeF E B R (CTree E B R)) (k : R → CTree E B S)
    (onReturn : R → CTreeF E B S (CTree E B S)) : CTreeF E B S (CTree E B S) :=
  match o with
  | .ret r => onReturn r
  | .stuck => .stuck
  | .step t => .step (t >>= k)
  | .guard t => .guard (t >>= k)
  | .vis e h => .vis e fun x => h x >>= k
  | .br c h => .br c fun x => h x >>= k

theorem observe_bind (t : CTree E B R) (k : R → CTree E B S) :
    observe (t >>= k) = CTreeF.bind (observe t) k (fun x => (k x).observe) := by
  refine (observe_bind' t k).trans ?_
  cases observe t <;> rfl

@[simp] theorem pure_bind' (r : R) (k : R → CTree E B S) : pure r >>= k = k r :=
  observe_inj (by rw [observe_bind, observe_pure]; rfl)
@[simp] theorem stuck_bind (k : R → CTree E B S) : CTree.stuck >>= k = .stuck :=
  observe_inj (by rw [observe_bind, observe_stuck, observe_stuck]; rfl)
@[simp] theorem step_bind (t : CTree E B R) (k : R → CTree E B S) :
    t.step >>= k = .step (t >>= k) :=
  observe_inj (by rw [observe_bind, observe_step, observe_step]; rfl)
@[simp] theorem guard_bind (t : CTree E B R) (k : R → CTree E B S) :
    t.guard >>= k = .guard (t >>= k) :=
  observe_inj (by rw [observe_bind, observe_guard, observe_guard]; rfl)
@[simp] theorem vis_bind (e : E.I) (h : E.O e → CTree E B R) (k : R → CTree E B S) :
    CTree.vis e h >>= k = .vis e fun x => h x >>= k :=
  observe_inj (by rw [observe_bind, observe_vis, observe_vis]; rfl)
@[simp] theorem br_bind (c : B.I) (h : B.O c → CTree E B R) (k : R → CTree E B S) :
    CTree.br c h >>= k = .br c fun x => h x >>= k :=
  observe_inj (by rw [observe_bind, observe_br, observe_br]; rfl)

instance : LawfulMonad (CTree.{u} E B) :=
  LawfulMonad.mk' _ (id_map := fun t => bind_ret' t) (pure_bind := fun x f => pure_bind' x f)
    (bind_assoc := bind_assoc')

/-- The closure of `r` under a common prefix `t >>= ·`. -/
inductive BindClo (r : CTree E B R → CTree E B R → Prop) : CTree E B R → CTree E B R → Prop
  | intro {S : Type u} (t : CTree E B S) (k k' : S → CTree E B R) :
      (∀ x, r (k x) (k' x) ∨ k x = k' x) → BindClo r (t >>= k) (t >>= k')

theorem BindClo.of {r : CTree E B R → CTree E B R → Prop} {a b : CTree E B R}
    (h : r a b ∨ a = b) : BindClo r a b := by
  have := BindClo.intro (r := r) (pure PUnit.unit : CTree E B PUnit) (fun _ => a) (fun _ => b)
    (fun _ => h)
  simpa only [pure_bind'] using this

/-- Bisimulation up to bind and equality. -/
theorem bisim_bind (r : CTree E B R → CTree E B R → Prop)
    (h : ∀ t u, r t u → CTreeF.Matches (BindClo r) (observe t) (observe u)) :
    ∀ t u, r t u → t = u := by
  intro t u htu
  refine bisim (BindClo r) ?_ t u (.of (.inl htu))
  rintro _ _ ⟨t, k, k', hk⟩
  rw [observe_bind, observe_bind]
  cases observe t with
  | ret x =>
    rcases hk x with hr | he
    · exact h _ _ hr
    · simp only [CTreeF.bind, he]
      exact CTreeF.Matches.refl (fun a => .of (.inr rfl)) _
  | stuck => exact .stuck
  | step t => exact .step (.intro t k k' hk)
  | guard t => exact .guard (.intro t k k' hk)
  | vis e g => exact .vis e fun x => .intro (g x) k k' hk
  | br c g => exact .br c fun x => .intro (g x) k k' hk

/-! ## Iteration -/

/-- One layer of `iter body`, from the rest of the current turn. -/
private def iterF (body : I → CTree E B (I ⊕ R)) (t : CTree E B (I ⊕ R)) :
    CTreeF E B R (CTree E B (I ⊕ R)) :=
  match observe t with
  | .ret (.inl j) => .guard (body j)
  | .ret (.inr r) => .ret r
  | .stuck => .stuck
  | .step t => .step t
  | .guard t => .guard t
  | .vis e k => .vis e k
  | .br c k => .br c k

/-- `iter body i` runs `body i`; on `inl j` it starts again from `j` behind a `guard`, on `inr r`
it returns `r` (Rocq `CTree.iter`). -/
def CTree.iter (body : I → CTree E B (I ⊕ R)) (i : I) : CTree E B R :=
  corec (iterF body) (body i)

/-- One loop turn guards a back edge and returns an exit value directly. -/
def CTree.iterK (body : I → CTree E B (I ⊕ R)) : I ⊕ R → CTree E B R
  | .inl j => .guard (.iter body j)
  | .inr r => .ret r

theorem unfold_iter (body : I → CTree E B (I ⊕ R)) (i : I) :
    iter body i = body i >>= iterK body := by
  refine bisim' (fun a b => ∃ t : CTree E B (I ⊕ R), a = corec (iterF body) t ∧
    b = t >>= iterK body) ?_ _ _ ⟨body i, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rw [observe_corec, observe_bind, iterF]
  cases observe t with
  | ret x =>
    cases x with
    | inl j => simp only [CTreeF.bind, iterK, observe_guard]; exact .guard (.inr rfl)
    | inr r => simp only [CTreeF.bind, iterK, observe_ret]; exact .ret r
  | stuck => exact .stuck
  | step t => exact .step (.inl ⟨t, rfl, rfl⟩)
  | guard t => exact .guard (.inl ⟨t, rfl, rfl⟩)
  | vis e k => exact .vis e fun x => .inl ⟨k x, rfl, rfl⟩
  | br c k => exact .br c fun x => .inl ⟨k x, rfl, rfl⟩

theorem observe_iter (body : I → CTree E B (I ⊕ R)) (i : I) :
    (iter body i).observe = (body i >>= iterK body).observe :=
  congrArg observe (unfold_iter body i)

/-- A branching whose every branch first takes an observable step. -/
def CTree.brS (c : B.I) (k : B.O c → CTree E B R) : CTree E B R := .br c fun x => .step (k x)

theorem brS_eq (c : B.I) (k : B.O c → CTree E B R) :
    CTree.brS c k = .br c fun x => .step (k x) := rfl

@[simp] theorem brS_bind (c : B.I) (h : B.O c → CTree E B R) (k : R → CTree E B S) :
    CTree.brS c h >>= k = .brS c fun x => h x >>= k := by
  simp only [CTree.brS, br_bind, step_bind]

@[simp] theorem map_stuck (f : R → S) : f <$> (CTree.stuck : CTree E B R) = .stuck := stuck_bind _
@[simp] theorem map_step (f : R → S) (t : CTree E B R) : f <$> t.step = (f <$> t).step :=
  step_bind t _
@[simp] theorem map_guard (f : R → S) (t : CTree E B R) : f <$> t.guard = (f <$> t).guard :=
  guard_bind t _
@[simp] theorem map_vis (f : R → S) (e : E.I) (h : E.O e → CTree E B R) :
    f <$> CTree.vis e h = .vis e fun x => f <$> h x := vis_bind e h _
@[simp] theorem map_br (f : R → S) (c : B.I) (h : B.O c → CTree E B R) :
    f <$> CTree.br c h = .br c fun x => f <$> h x := br_bind c h _
@[simp] theorem map_brS (f : R → S) (c : B.I) (h : B.O c → CTree E B R) :
    f <$> CTree.brS c h = .brS c fun x => f <$> h x := brS_bind c h _

theorem map_id (t : CTree E B R) : id <$> t = t := id_map t

theorem map_map (f : R → S) (g : S → T) (t : CTree E B R) :
    g <$> (f <$> t) = (g ∘ f) <$> t := (comp_map f g t).symm

theorem bind_map (f : R → S) (t : CTree E B R) (k : S → CTree E B T) :
    (f <$> t) >>= k = t >>= (k ∘ f) := bind_map_left f t k

theorem map_bind (f : S → T) (t : CTree E B R) (k : R → CTree E B S) :
    f <$> (t >>= k) = t >>= fun x => f <$> k x := _root_.map_bind f t k

theorem bind_pure (t : CTree E B R) : t >>= pure = t := _root_.bind_pure t

theorem bind_assoc (t : CTree E B R) (k : R → CTree E B S) (h : S → CTree E B T) :
    (t >>= k) >>= h = t >>= fun x => k x >>= h := LawfulMonad.bind_assoc t k h

theorem map_eq_bind_pure (f : R → S) (t : CTree E B R) :
    f <$> t = t >>= fun x => pure (f x) := rfl

@[simp] theorem ret_eq_ret_iff {r s : R} : (CTree.ret r : CTree E B R) = .ret s ↔ r = s :=
  ⟨fun h => by simpa using congrArg CTree.observe h, fun h => h ▸ rfl⟩
@[simp] theorem step_eq_step_iff {t u : CTree E B R} : t.step = u.step ↔ t = u :=
  ⟨fun h => by simpa using congrArg CTree.observe h, fun h => h ▸ rfl⟩
@[simp] theorem guard_eq_guard_iff {t u : CTree E B R} : t.guard = u.guard ↔ t = u :=
  ⟨fun h => by simpa using congrArg CTree.observe h, fun h => h ▸ rfl⟩
@[simp] theorem vis_eq_vis_iff {e : E.I} {k h : E.O e → CTree E B R} :
    CTree.vis e k = .vis e h ↔ k = h :=
  ⟨fun h => by simpa using congrArg CTree.observe h, fun h => h ▸ rfl⟩
@[simp] theorem br_eq_br_iff {c : B.I} {k h : B.O c → CTree E B R} :
    CTree.br c k = .br c h ↔ k = h :=
  ⟨fun h => by simpa using congrArg CTree.observe h, fun h => h ▸ rfl⟩

@[simp] theorem observe_brS (c : B.I) (k : B.O c → CTree E B R) :
    (CTree.brS c k).observe = .br c fun x => .step (k x) := observe_br c _

/-- An event of a sub-interface `E₁ -< E`. -/
def CTree.vis' {E₁ : Effect.{u}} [E₁ -< E] (e : E₁.I) (k : E₁.O e → CTree E B R) :
    CTree E B R :=
  .vis (Subeffect.map e).1 fun x => k ((Subeffect.map e).2 x)

/-- A branching over a sub-interface `B₁ -< B`. -/
def CTree.br' {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (k : B₁.O c → CTree E B R) :
    CTree E B R :=
  .br (Subeffect.map c).1 fun x => k ((Subeffect.map c).2 x)

/-- A branching over a sub-interface `B₁ -< B` whose branches first take a step. -/
def CTree.brS' {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (k : B₁.O c → CTree E B R) :
    CTree E B R :=
  .br' c fun x => .step (k x)

/-- A subeffect embedding whose answer conversion is surjective, as for Rocq's `-<` (which
preserves answer types): every answer of the sub-interface is reachable. Needed to show that every
branch of an injected branching (`br'`, `br2`, …) is taken. -/
class LawfulSubeffect (E₁ E₂ : Effect.{u}) [E₁ -< E₂] : Prop where
  map_surj : ∀ (i : E₁.I) (x : E₁.O i), ∃ y, (Subeffect.map (E₂ := E₂) i).2 y = x

instance {E₁ : Effect.{u}} : LawfulSubeffect E₁ E₁ := ⟨fun _ x => ⟨x, rfl⟩⟩

instance {E₁ E₂ E' : Effect.{u}} [E₁ -< E'] [E₂ -< E'] [h₁ : LawfulSubeffect E₁ E']
    [h₂ : LawfulSubeffect E₂ E'] : LawfulSubeffect (E₁ ⊕ₑ E₂) E' where
  map_surj
    | .inl i, x => h₁.map_surj i x
    | .inr i, x => h₂.map_surj i x

instance (priority := mid) {E₁ E₂ E' : Effect.{u}} [E₁ -< E₂] [h : LawfulSubeffect E₁ E₂] :
    LawfulSubeffect E₁ (E₂ ⊕ₑ E') where
  map_surj i x := h.map_surj i x

instance (priority := low) {E₁ E₂ E' : Effect.{u}} [E₁ -< E₂] [h : LawfulSubeffect E₁ E₂] :
    LawfulSubeffect E₁ (E' ⊕ₑ E₂) where
  map_surj i x := h.map_surj i x

/-- Atomic tree triggering a single event. -/
def CTree.trigger (e : E.I) : CTree.{u} E B (E.O e) := .vis e pure
/-- Atomic tree triggering a single event of a sub-interface. -/
def CTree.trigger' (E₁ : Effect.{u}) [E₁ -< E] (e : E₁.I) : CTree.{u} E B (E₁.O e) := .vis' e pure
/-- Atomic tree with a single branching. -/
def CTree.branch (c : B.I) : CTree.{u} E B (B.O c) := .br c pure
/-- Atomic tree with a single branching over a sub-interface. -/
def CTree.branch' (B₁ : Effect.{u}) [B₁ -< B] (c : B₁.I) : CTree.{u} E B (B₁.O c) := .br' c pure
@[simp] theorem vis'_bind {E₁ : Effect.{u}} [E₁ -< E] (e : E₁.I) (h : E₁.O e → CTree E B R)
    (k : R → CTree E B S) : CTree.vis' e h >>= k = .vis' e fun x => h x >>= k := by
  simp only [CTree.vis', vis_bind]
@[simp] theorem br'_bind {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (h : B₁.O c → CTree E B R)
    (k : R → CTree E B S) : CTree.br' c h >>= k = .br' c fun x => h x >>= k := by
  simp only [CTree.br', br_bind]
@[simp] theorem brS'_bind {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (h : B₁.O c → CTree E B R)
    (k : R → CTree E B S) : CTree.brS' c h >>= k = .brS' c fun x => h x >>= k := by
  simp only [CTree.brS', CTree.br', br_bind, step_bind]

/-! ## Bounded branching -/

section Branching
variable (t u : CTree E B R)

def CTree.br2 [B2 -< B] : CTree E B R :=
  .br' (B₁ := B2) ⟨⟩ fun b : ULift Bool => if b.down then t else u
def CTree.brS2 [B2 -< B] : CTree E B R :=
  .brS' (B₁ := B2) ⟨⟩ fun b : ULift Bool => if b.down then t else u
/-- Finite branching over `n` branches. -/
def CTree.brn [Bn -< B] (n : Nat) (k : Fin n → CTree E B R) : CTree E B R :=
  .br' (B₁ := Bn) ⟨n⟩ fun x : ULift (Fin n) => k x.down
def CTree.brSn [Bn -< B] (n : Nat) (k : Fin n → CTree E B R) : CTree E B R :=
  .brS' (B₁ := Bn) ⟨n⟩ fun x : ULift (Fin n) => k x.down

end Branching

/-! ## Loops -/

/-- Silent divergence. -/
def CTree.spin : CTree E B R :=
  .iter (fun _ : PUnit.{u+1} => .ret (.inl PUnit.unit)) PUnit.unit
/-- Observable divergence, guarding the back edge after the step. -/
def CTree.spinS : CTree E B R :=
  .iter (fun _ : PUnit.{u+1} => .step (.ret (.inl PUnit.unit))) PUnit.unit
def CTree.spin_gen (c : B.I) : CTree E B R :=
  .iter (fun _ : PUnit.{u+1} => .br c fun _ => .ret (.inl PUnit.unit)) PUnit.unit
def CTree.spinS_gen (c : B.I) : CTree E B R :=
  .iter (fun _ : PUnit.{u+1} => .brS c fun _ => .ret (.inl PUnit.unit)) PUnit.unit

/-- Repeat a computation forever, guarding each iteration. -/
def CTree.forever (k : R → CTree E B R) (i : R) : CTree E B R :=
  .iter (fun j => Sum.inl <$> k j) i

/-- Take an observable step before each guarded back edge. -/
def CTree.iterS (s : I → CTree E B (I ⊕ R)) (i : I) : CTree E B R :=
  .iter (fun j => s j >>= fun
    | .inl j' => .step (.ret (.inl j'))
    | .inr r => .ret (.inr r)) i

theorem unfold_spin : (CTree.spin : CTree E B R) = .guard .spin :=
  (unfold_iter _ _).trans (pure_bind' _ _)
theorem unfold_spinS : (CTree.spinS : CTree E B R) = .step (.guard .spinS) :=
  (unfold_iter _ _).trans (by simp [iterK, CTree.spinS])
theorem unfold_spin_gen (c : B.I) :
    (CTree.spin_gen c : CTree E B R) = .br c fun _ => .guard (.spin_gen c) :=
  (unfold_iter _ _).trans (by simp [iterK, CTree.spin_gen])
theorem unfold_spinS_gen (c : B.I) :
    (CTree.spinS_gen c : CTree E B R) = .br c fun _ => .step (.guard (.spinS_gen c)) :=
  (unfold_iter _ _).trans (by simp [iterK, CTree.spinS_gen, CTree.brS])

@[simp] theorem observe_spin : (CTree.spin : CTree E B R).observe = .guard .spin := by
  rw [unfold_spin, observe_guard, ← unfold_spin]
@[simp] theorem observe_spinS : (CTree.spinS : CTree E B R).observe = .step (.guard .spinS) := by
  rw [unfold_spinS, observe_step, ← unfold_spinS]
@[simp] theorem observe_spin_gen (c : B.I) :
    (CTree.spin_gen c : CTree E B R).observe = .br c fun _ => .guard (.spin_gen c) := by
  rw [unfold_spin_gen, observe_br, ← unfold_spin_gen]
@[simp] theorem observe_spinS_gen (c : B.I) :
    (CTree.spinS_gen c : CTree E B R).observe = .br c fun _ => .step (.guard (.spinS_gen c)) := by
  rw [unfold_spinS_gen, observe_br, ← unfold_spinS_gen]

theorem observe_map (f : R → S) (t : CTree E B R) :
    observe (f <$> t) = CTreeF.map f (f <$> ·) (observe t) := by
  rw [map_eq_bind_pure, observe_bind]
  cases observe t <;> simp [CTreeF.bind, CTreeF.map]

theorem unfold_forever (k : R → CTree E B R) (i : R) :
    forever k i = k i >>= fun j => .guard (forever k j) := by
  rw [forever, unfold_iter, bind_map_left]; rfl

theorem unfold_iterS (s : I → CTree E B (I ⊕ R)) (i : I) :
    iterS s i = s i >>= fun
      | .inl j => .step (.guard (iterS s j))
      | .inr r => .ret r := by
  rw [iterS, unfold_iter, LawfulMonad.bind_assoc]
  apply congrArg (s i >>= ·)
  funext a
  cases a <;> simp [iterK, iterS]

/-! ## Constructor mismatches -/

section Mismatch
variable {r r' : R} {t t' : CTree E B R} {e e' : E.I} {c c' : B.I}
  {ke : E.O e → CTree E B R} {ke' : E.O e' → CTree E B R}
  {kc : B.O c → CTree E B R} {kc' : B.O c' → CTree E B R}

@[simp] theorem pure_ne_stuck : (pure r : CTree E B R) ≠ .stuck :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem pure_ne_step : (pure r : CTree E B R) ≠ .step t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem pure_ne_guard : (pure r : CTree E B R) ≠ .guard t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem pure_ne_vis : (pure r : CTree E B R) ≠ .vis e' ke' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem pure_ne_br : (pure r : CTree E B R) ≠ .br c' kc' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem stuck_ne_pure : (.stuck : CTree E B R) ≠ pure r' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem stuck_ne_step : (.stuck : CTree E B R) ≠ .step t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem stuck_ne_guard : (.stuck : CTree E B R) ≠ .guard t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem stuck_ne_vis : (.stuck : CTree E B R) ≠ .vis e' ke' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem stuck_ne_br : (.stuck : CTree E B R) ≠ .br c' kc' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem step_ne_pure : (.step t : CTree E B R) ≠ pure r' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem step_ne_stuck : (.step t : CTree E B R) ≠ .stuck :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem step_ne_guard : (.step t : CTree E B R) ≠ .guard t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem step_ne_vis : (.step t : CTree E B R) ≠ .vis e' ke' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem step_ne_br : (.step t : CTree E B R) ≠ .br c' kc' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem guard_ne_pure : (.guard t : CTree E B R) ≠ pure r' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem guard_ne_stuck : (.guard t : CTree E B R) ≠ .stuck :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem guard_ne_step : (.guard t : CTree E B R) ≠ .step t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem guard_ne_vis : (.guard t : CTree E B R) ≠ .vis e' ke' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem guard_ne_br : (.guard t : CTree E B R) ≠ .br c' kc' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem vis_ne_pure : (.vis e ke : CTree E B R) ≠ pure r' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem vis_ne_stuck : (.vis e ke : CTree E B R) ≠ .stuck :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem vis_ne_step : (.vis e ke : CTree E B R) ≠ .step t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem vis_ne_guard : (.vis e ke : CTree E B R) ≠ .guard t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem vis_ne_br : (.vis e ke : CTree E B R) ≠ .br c' kc' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem br_ne_pure : (.br c kc : CTree E B R) ≠ pure r' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem br_ne_stuck : (.br c kc : CTree E B R) ≠ .stuck :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem br_ne_step : (.br c kc : CTree E B R) ≠ .step t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem br_ne_guard : (.br c kc : CTree E B R) ≠ .guard t' :=
  fun h => by simpa using congrArg CTree.observe h
@[simp] theorem br_ne_vis : (.br c kc : CTree E B R) ≠ .vis e' ke' :=
  fun h => by simpa using congrArg CTree.observe h

@[simp] theorem pure_eq_pure_iff : (pure r : CTree E B R) = pure r' ↔ r = r' :=
  ⟨fun h => by simpa using congrArg CTree.observe h, fun h => h ▸ rfl⟩

theorem vis_eq_vis_iff' : (.vis e ke : CTree E B R) = .vis e' ke' ↔ e = e' ∧ HEq ke ke' :=
  ⟨fun h => by simpa using congrArg CTree.observe h, fun ⟨h1, h2⟩ => by cases h1; cases h2; rfl⟩

theorem br_eq_br_iff' : (.br c kc : CTree E B R) = .br c' kc' ↔ c = c' ∧ HEq kc kc' :=
  ⟨fun h => by simpa using congrArg CTree.observe h, fun ⟨h1, h2⟩ => by cases h1; cases h2; rfl⟩

theorem spin_ne_pure : (CTree.spin : CTree E B R) ≠ pure r :=
  fun h => by simpa using congrArg CTree.observe h
theorem spin_ne_stuck : (CTree.spin : CTree E B R) ≠ .stuck :=
  fun h => by simpa using congrArg CTree.observe h
theorem spinS_ne_pure : (CTree.spinS : CTree E B R) ≠ pure r :=
  fun h => by simpa using congrArg CTree.observe h
theorem spinS_ne_stuck : (CTree.spinS : CTree E B R) ≠ .stuck :=
  fun h => by simpa using congrArg CTree.observe h

end Mismatch

/-! ## Equations of atomic trees -/

section Atomic
variable {Y : Type u}

@[simp] theorem bind_trigger (e : E.I) (k : E.O e → CTree E B Y) :
    CTree.trigger e >>= k = .vis e k := by
  simp [CTree.trigger]

@[simp] theorem bind_branch (c : B.I) (k : B.O c → CTree E B Y) :
    CTree.branch c >>= k = .br c k := by
  simp [CTree.branch]

@[simp] theorem bind_trigger' {E₁ : Effect.{u}} [E₁ -< E] (e : E₁.I) (k : E₁.O e → CTree E B Y) :
    CTree.trigger' E₁ e >>= k = .vis' e k := by
  simp [CTree.trigger']

@[simp] theorem bind_branch' {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (k : B₁.O c → CTree E B Y) :
    CTree.branch' B₁ c >>= k = .br' c k := by
  simp [CTree.branch']

end Atomic

section BindInv
variable {X Y : Type u}
variable {t : CTree E B X} {k : X → CTree E B Y}

theorem observe_bind_ret_inv {r : Y} (h : (t >>= k).observe = .ret r) :
    ∃ x, t.observe = .ret x ∧ (k x).observe = .ret r := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact ⟨x, rfl, h⟩
  | _ => cases h

theorem observe_bind_stuck_inv (h : (t >>= k).observe = .stuck) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .stuck) ∨
      t.observe = .stuck := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | stuck => exact .inr rfl
  | _ => cases h

theorem observe_bind_guard_inv {u : CTree E B Y} (h : (t >>= k).observe = .guard u) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .guard u) ∨
      ∃ t', t.observe = .guard t' ∧ u = t' >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | guard t' => cases h; exact .inr ⟨_, rfl, rfl⟩
  | _ => cases h

theorem observe_bind_step_inv {u : CTree E B Y} (h : (t >>= k).observe = .step u) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .step u) ∨
      ∃ t', t.observe = .step t' ∧ u = t' >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | step t' => cases h; exact .inr ⟨_, rfl, rfl⟩
  | _ => cases h

theorem observe_bind_vis_inv {e : E.I} {g : E.O e → CTree E B Y} (h : (t >>= k).observe = .vis e g) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .vis e g) ∨
      ∃ k₀, t.observe = .vis e k₀ ∧ ∀ x, g x = k₀ x >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | vis _ k₀ => cases h; exact .inr ⟨_, rfl, fun _ => rfl⟩
  | _ => cases h

theorem observe_bind_br_inv {c : B.I} {g : B.O c → CTree E B Y} (h : (t >>= k).observe = .br c g) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .br c g) ∨
      ∃ k₀, t.observe = .br c k₀ ∧ ∀ x, g x = k₀ x >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | br _ k₀ => cases h; exact .inr ⟨_, rfl, fun _ => rfl⟩
  | _ => cases h

end BindInv

/-! ## Instances -/

instance : MonadIter (CTree.{u} E B) where
  iter body init := CTree.iter body init

instance {E₁ : Effect.{u}} [E₁ -< E] : MonadTrigger E₁ (CTree.{u} E B) := ⟨CTree.trigger' E₁⟩
instance {B₁ : Effect.{u}} [B₁ -< B] : MonadBr B₁ (CTree.{u} E B) := ⟨CTree.branch' B₁⟩
instance : MonadStuck (CTree.{u} E B) := ⟨.stuck⟩
instance : MonadStep (CTree.{u} E B) := ⟨.step (pure ⟨⟩)⟩

end CTree
