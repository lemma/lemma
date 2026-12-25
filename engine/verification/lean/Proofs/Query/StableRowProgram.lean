module
public import Proofs.Query.StableDemand
public import Proofs.Plan.OccLean

/-! A family of projections through the first row. The entry guard is
missing and the list has the empty fallback. The two applications of
each lower definition have distinct sites. -/

@[expose] public section
namespace Lemma.Ir.RowFork

open Lemma.Proofs Lemma.Link.RequiredLoop

def flag : Ty := .elem .boolean
def result (e : Expr) : MemberDecl := ⟨0,flag,0,e,[]⟩
def branch (f site : Nat) : Expr := .project (.apply f site []) 0 {f} flag
def body : Nat → Expr
  | 0 => .boolean true
  | f + 1 => .and [branch f 0,branch f 1]
def level (d : Nat) : Definition := ⟨[result (body d)],[],[]⟩

def guard : MemberDecl := result (.given 0 none)
def rows (n : Nat) : MemberDecl :=
  ⟨1,.list (.inst {n}),1,.given 1 (some (.list [] (.inst {n}))),[]⟩
def field (n : Nat) : Expr := .project (.first (.name 1)) 0 {n} flag
def choice (n : Nat) : Expr := .choose (field n) [(.name 0,.boolean true)] flag
def entry (n : Nat) : MemberDecl := ⟨2,flag,2,choice n,[]⟩
def root (n : Nat) : Definition := ⟨[guard,rows n,entry n],[],[]⟩

def program (n : Nat) : Program :=
  ⟨(List.range (n+2)).map (fun d => if d = n+1 then root n else level d),[],n+1⟩

def leaf : Ann := .node 0 0 []
def call (d : Nat) : Ann := .node (2*d+1) 0 [leaf]
def levelAnn : Nat → Ann
  | 0 => leaf
  | d + 1 => .node (2*d+2) 0 [call d,call d]
def rowAnn : Ann := .node 1 0 [leaf]
def projectAnn (n : Nat) : Ann := .node (2*n+4) 0 [.node 3 0 [.node 2 0 []]]
def choiceAnn (n : Nat) : Ann := .node (2*n+5) 0 [projectAnn n,.node 1 0 [],leaf]
def annotations (n : Nat) : Annotations :=
  ⟨fun d l => if d = n+1 then match l with
    | 0 => leaf
    | 1 => rowAnn
    | 2 => choiceAnn n
    | _ => default
  else if d ≤ n ∧ l = 0 then levelAnn d else default, fun _ _ _ => leaf, fun _ _ _ => 0⟩

def context (n : Nat) : Ctx := ⟨program n,fun _ => none,δRust,annotations n⟩
def frame (n l : Nat) := (Instance.mk (n+1) [] []).frame l
def place (n : Nat) : Place := ⟨frame n 2, choice n⟩

variable {n d : Nat} {D : Definition}

theorem length (n : Nat) : (program n).definitions.length = n+2 := by simp [program]

theorem root_at (n : Nat) : (program n).definitions[n+1]? = some (root n) := by
  simp [program]

theorem level_at (h : d ≤ n) : (program n).definitions[d]? = some (level d) := by
  simp [program, List.getElem?_map, List.getElem?_range (show d < n+2 by omega),
    show d ≠ n+1 by omega]

theorem cases_def (h : (program n).definitions[d]? = some D) :
    (d = n+1 ∧ D = root n) ∨ (d ≤ n ∧ D = level d) := by
  have bound := (List.getElem?_eq_some_iff.mp h).1
  rw [length] at bound
  by_cases eq : d = n+1
  · subst d
    exact .inl ⟨rfl,Option.some.inj (h.symm.trans (root_at n))⟩
  · exact .inr ⟨by omega, Option.some.inj (h.symm.trans (level_at (by omega)))⟩

theorem level_type (h : d ≤ n) : (program n).memberTy d 0 = some flag := by
  rw [Program.memberTy, level_at h]
  rfl

theorem guard_type (n : Nat) : (program n).memberTy (n+1) 0 = some flag := by
  rw [Program.memberTy, root_at]
  rfl

theorem rows_type (n : Nat) : (program n).memberTy (n+1) 1 = some (rows n).ty := by
  rw [Program.memberTy, root_at]
  rfl

theorem level_ann (h : d ≤ n) : (annotations n).member d 0 = levelAnn d := by
  simp [annotations,h, show d ≠ n+1 by omega]

theorem level_rank (d : Nat) : (levelAnn d).rank = 2*d := by
  cases d <;> simp [levelAnn,Ann.rank,leaf,Nat.mul_succ]

theorem root_ann (n : Nat) :
    (annotations n).member (n+1) 0 = leaf ∧ (annotations n).member (n+1) 1 = rowAnn ∧
    (annotations n).member (n+1) 2 = choiceAnn n := by simp [annotations]

theorem fork (n : Nat) : MemberFork (program n) (body n) n := by
  suffices ∀ d ≤ n, MemberFork (program n) (body d) d from this n le_rfl
  intro d
  induction d with
  | zero => exact fun _ => .leaf _
  | succ f ih =>
    intro h
    exact .branch (m := result (body f)) (by decide) (level_at (by omega)) rfl (ih (by omega))

theorem pending (n : Nat) :
    MayBePresent ((context n).widening (annotations n)) (place n) ∧
    RequiredRule.Needs (bare (context n)) (Rc (bare (context n)) (some 0)) (place n) ⟨frame n 2,field n⟩ :=
  missing_guard_pending (c := context n) (Φ := frame n 2) (m := guard)
    rfl (root_at n) rfl rfl rfl (field n) (.boolean true) flag

end Lemma.Ir.RowFork
