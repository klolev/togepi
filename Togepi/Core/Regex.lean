module

public import Regex.Data.Expr

@[expose] public section

namespace Togepi.Cel

def wordCharacter (c : Option Char) : Bool := c.any fun c => c.isAlphanum || c == '_'

open Regex.Data in
def nullable (previous next : Option Char) : Expr → Bool
  | .empty | .char _ | .classes _ => false
  | .epsilon | .star _ _ => true
  | .anchor .start => previous.isNone
  | .anchor .eos => next.isNone
  | .anchor .wordBoundary => wordCharacter previous != wordCharacter next
  | .anchor .nonWordBoundary => wordCharacter previous == wordCharacter next
  | .group _ e => nullable previous next e
  | .alternate first second => nullable previous next first || nullable previous next second
  | .concat first second => nullable previous next first && nullable previous next second

open Regex.Data in
def alternate : Expr → Expr → Expr
  | .empty, e | e, .empty => e
  | first, second => .alternate first second

open Regex.Data in
def concat : Expr → Expr → Expr
  | .empty, _ | _, .empty => .empty
  | .epsilon, e => e
  | first, second => .concat first second

open Regex.Data in
def derive (previous : Option Char) (c : Char) : Expr → Expr
  | .empty | .epsilon | .anchor _ => .empty
  | .char d => if c == d then .epsilon else .empty
  | .classes classes => if classes.mem c then .epsilon else .empty
  | .group _ e => derive previous c e
  | .alternate first second => alternate (derive previous c first) (derive previous c second)
  | .concat first second =>
    let left := concat (derive previous c first) second
    if nullable previous (some c) first then alternate left (derive previous c second) else left
  | .star greedy e => concat (derive previous c e) (.star greedy e)

def matchesPrefix (pattern : Regex.Data.Expr) (previous : Option Char) : List Char → Bool
  | [] => nullable previous none pattern
  | c :: rest => nullable previous (some c) pattern || matchesPrefix (derive previous c pattern) (some c) rest

def search (pattern : Regex.Data.Expr) (previous : Option Char) : List Char → Bool
  | [] => matchesPrefix pattern previous []
  | c :: rest => matchesPrefix pattern previous (c :: rest) || search pattern (some c) rest

def matchesRegex (pattern : Regex.Data.Expr) (text : String) : Bool := search pattern none text.toList

end Togepi.Cel
