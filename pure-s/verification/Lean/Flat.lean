import Garden
namespace Pure
open Tree

def flat : Tree → List Bool
  | s => [false]
  | app l r => true :: (flat l ++ flat r)

def pattern (t : Tree) (l : List Bool) : Prop := ∃ a b, l = a ++ flat t ++ b

def chain : Nat → Tree
  | 0 => s
  | n+1 => s ◁ chain n

def guard := chain 12

inductive Sub : Tree → Tree → Prop
  | here (x) : Sub x x
  | left {x y} (b) : Sub x y → Sub x (y ◁ b)
  | right {x y} (a) : Sub x y → Sub x (a ◁ y)

end Pure
