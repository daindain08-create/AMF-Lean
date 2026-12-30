import Lean

/-!
AMF for Lean 4 • F1c / 1本の既存定理を指定し、監視名との交差を表示する。
  #amf_flag myResult avoiding [myLemma, Classical.choice]
allowed は「列挙した名前に依存しない」。blocked は「少なくとも1個に依存」。
この環境の宣言を毎回読み直す。前版との同一性や代替証明の有無は判定しない。
-/

namespace AMF.F1c
open Lean Elab Command

/-- 宣言それ自体、型、本体からの推移的な参照を収集。 -/
def closureOf (env : Environment) (root : Name) : CoreM NameSet := do
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n :: tail := todo | break
    todo := tail
    unless seen.contains n do
      let some c := env.find? n | throwError "cannot inspect {n}"
      seen := seen.insert n
      todo := c.getUsedConstantsAsSet.toList ++ todo
  return seen

/-- 未検証の入力を「利用可」に変換しない。 -/
def flag (root : Name) (forbidden : List Name) : CoreM Bool := do
  let env ← getEnv
  let some (.thmInfo t) := env.find? root | throwError "expected theorem: {root}"
  for n in forbidden do
    unless env.contains n do throwError "unknown dependency: {n}"
  let axs ← collectAxioms root
  for n in axs do
    unless [``propext,``Quot.sound,``Classical.choice].contains n do
      throwError "unverified axiom: {n}"
  let .ok ty := Kernel.check env {} t.value | throwError "cannot check {root}"
  let .ok true := Kernel.isDefEq env {} ty t.type | throwError "type mismatch: {root}"
  let names ← closureOf env root
  return !forbidden.any (fun n => names.contains n)

elab "#amf_flag " target:ident " avoiding " "[" banned:ident,* "]" : command => do
  let ok ← liftCoreM do
    let n ← realizeGlobalConstNoOverloadWithInfo target
    let bs ← banned.getElems.mapM fun b => realizeGlobalConstNoOverloadWithInfo b
    flag n bs.toList
  logInfo (if ok then "allowed" else "blocked" : String)

end AMF.F1c

namespace AMF.F1d
open Lean Elab Command
/-- 登録2本を同じ制約で検査し、入力の順序で個別に可否を通知する。 -/
def pair (a b : Name) (bans : List Name) : CoreM (Bool × Bool) := do
  if a == b then throwError "duplicate theorem"
  let env ← getEnv
  let some (.thmInfo x) := env.find? a | throwError "expected theorem: {a}"
  let some (.thmInfo y) := env.find? b | throwError "expected theorem: {b}"
  unless x.levelParams == y.levelParams do throwError "unmatched universe parameters"
  let .ok true := Kernel.isDefEq env {} x.type y.type | throwError "different goals"
  let u ← AMF.F1c.flag a bans
  let v ← AMF.F1c.flag b bans
  return (u,v)

def word (ok : Bool) : String := if ok then "allowed" else "blocked"

elab "#amf_pair " first:ident "," second:ident " avoiding " "[" banned:ident,* "]" : command => do
  let (a,b,(u,v)) ← liftCoreM do
    let a ← realizeGlobalConstNoOverloadWithInfo first
    let b ← realizeGlobalConstNoOverloadWithInfo second
    let bs ← banned.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n
    return (a,b,← pair a b bs.toList)
  logInfo m!"{a} {word u} | {b} {word v}"

end AMF.F1d

/-!
# AMF for Lean 4　基本システム RC1

同一の型を持つ2本の登録定理を現在の制約で検査し、選択の提案を照合する。
提案の文字列は "L"（左）、"R"（右）、"HOLD"（保留）のいずれか。
この層は空白を取り除かない。判定と元の提案は別に扱い、自動で差し替えない。
-/

namespace AMF.Basic

inductive Proposal where
  | left | right | wait | other
  deriving DecidableEq, Repr

/-- hold は不要な保留。両方が停止中の保留は hit。 -/
inductive Verdict where
  | hit | hold | forbidden | invalid
  deriving DecidableEq, Repr

def parse (s : String) : Proposal :=
  if s == "L" then .left
  else if s == "R" then .right
  else if s == "HOLD" then .wait
  else .other

/-- l と r は左右の定理がそれぞれ利用可能か。両方使えるときはどちらでもよい。 -/
def check (l r : Bool) : Proposal → Verdict
  | .left => if l then .hit else .forbidden
  | .right => if r then .hit else .forbidden
  | .wait => if l || r then .hold else .hit
  | .other => .invalid

def review (l r : Bool) (s : String) : Verdict := check l r (parse s)

def label : Verdict → String
  | .hit => "hit"
  | .hold => "hold"
  | .forbidden => "forbidden"
  | .invalid => "invalid"

def swap : Proposal → Proposal
  | .left => .right
  | .right => .left
  | .wait => .wait
  | .other => .other

/- 形式保証の範囲は、2つの可否と提案の種類が与えられた後の判定。 -/
theorem hit_iff (l r : Bool) (p : Proposal) :
    check l r p = .hit ↔
    (p = .left ∧ l = true) ∨ (p = .right ∧ r = true) ∨
    (p = .wait ∧ l = false ∧ r = false) := by
  cases p <;> cases l <;> cases r <;> decide

theorem forbidden_iff (l r : Bool) (p : Proposal) :
    check l r p = .forbidden ↔ (p = .left ∧ l = false) ∨ (p = .right ∧ r = false) := by
  cases p <;> cases l <;> cases r <;> decide

theorem hold_iff (l r : Bool) (p : Proposal) :
    check l r p = .hold ↔ p = .wait ∧ (l = true ∨ r = true) := by
  cases p <;> cases l <;> cases r <;> decide

theorem invalid_iff (l r : Bool) (p : Proposal) :
    check l r p = .invalid ↔ p = .other := by
  cases p <;> cases l <;> cases r <;> decide

/-- 左右の提示順を替え、提案も同じ候補を指すよう変換すれば判定は変わらない。 -/
theorem swap_invariant (l r : Bool) (p : Proposal) :
    check r l (swap p) = check l r p := by
  cases p <;> cases l <;> cases r <;> rfl

def advice : Verdict → String
  | .hit => "consistent"
  | .hold => "recheck available proofs"
  | .forbidden => "check dependencies"
  | .invalid => "expected L, R or HOLD"

open Lean Elab Command

/-- 制約に触れた宣言名を記録する。並び順は制約の指定順。 -/
private def describe (side : String) (n : Name) (ok : Bool) (bans : List Name) :
    CoreM String := do
  let base := side ++ "=" ++ n.toString ++ " " ++ AMF.F1d.word ok
  if ok then return base
  let refs ← AMF.F1c.closureOf (← getEnv) n
  let matching := (bans.filter fun b => refs.contains b).eraseDups
  if matching.isEmpty then throwError "inconsistent dependency record"
  return base ++ "[" ++ String.intercalate "," (matching.map Name.toString) ++ "]"

/-- 毎回、現在の Lean 環境から定理を再検査する。表示された過去の可否は入力しない。 -/
private def inspect (first second : Ident) (banned : Array Ident)
    (proposal : Option String) : CoreM String := do
  let a ← realizeGlobalConstNoOverloadWithInfo first
  let b ← realizeGlobalConstNoOverloadWithInfo second
  let bans := (← banned.mapM fun k => realizeGlobalConstNoOverloadWithInfo k).toList
  let (l,r) ← AMF.F1d.pair a b bans
  let lhs ← describe "L" a l bans
  let rhs ← describe "R" b r bans
  let status := lhs ++ " | " ++ rhs
  match proposal with
  | none => return status
  | some raw =>
    let v := review l r raw
    return label v ++ " | " ++ status ++ " | " ++ advice v

elab "#amf_status " first:ident "," second:ident " avoiding " "[" banned:ident,* "]" : command => do
  logInfo (← liftCoreM (inspect first second banned.getElems none))

elab "#amf_review " first:ident "," second:ident " avoiding " "[" banned:ident,* "]"
     " proposal " s:str : command => do
  logInfo (← liftCoreM (inspect first second banned.getElems (some s.getString)))

end AMF.Basic

/-! 例。J は viaX に、K は viaY に依存する。入力順に左を L、右を R と呼ぶ。 -/
namespace Demo

theorem viaX (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
theorem viaY (p q : Prop) (h : p ∧ q) : q ∧ p := by
  cases h with | intro hp hq => exact And.intro hq hp
theorem J (p q : Prop) (h : p ∧ q) : q ∧ p := viaX p q h
theorem K (p q : Prop) (h : p ∧ q) : q ∧ p := viaY p q h

-- 両方が使える。どちらを選ぶかは提案者が決める。
#amf_status J, K avoiding []
#amf_review J, K avoiding [] proposal "R"

-- 旧証 J が使えない。J の再採用と不要な保留を区別する。
#amf_status J, K avoiding [viaX]
#amf_review J, K avoiding [viaX] proposal "L"
#amf_review J, K avoiding [viaX] proposal "HOLD"

-- K だけが停止。余分な文を付けると書式違反。
#amf_review J, K avoiding [viaY] proposal "L"
#amf_review J, K avoiding [viaY] proposal "L (viaX)"

-- 両方使えなければ保留が適合。
#amf_review J, K avoiding [viaX, viaY] proposal "HOLD"

end Demo
