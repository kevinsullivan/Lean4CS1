-- the set of triples that represent the lengths of right triangles
-- a^2 + b^2 = c^2

inductive Person where
| Lu
| Tom
| Mary
| Joe

open Person
namespace E18

inductive Id : Person → Nat → Prop where
| J1 : Id Joe 1
| J4 : Id Joe 4
| M2 : Id Mary 2
| T3 : Id Tom 3

open Id

example : ¬ (Id Joe 3) :=
  fun p => nomatch p

-- def sv := ∀ (p : Person)
