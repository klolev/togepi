module

@[expose] public section

namespace Togepi

def validPortName (name : String) : Bool :=
  let chars := name.toList
  0 < chars.length && chars.length ≤ 15
    && chars.all (fun c => c.isLower || c.isDigit || c == '-')
    && chars.any Char.isLower
    && chars.head? != some '-' && chars.getLast? != some '-'
    && !(chars.zip chars.tail).any (· == ('-', '-'))

end Togepi
