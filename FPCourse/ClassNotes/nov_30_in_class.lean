-- First order Prop Logic
-- model checkers
-- Alloy by Jackson
-- Predicate logic adds quantifiers and allows you to bring your own interpretation i.e. variables
-- first order predicate logic

-- first order determines what you can quantify over. you can quantify over the elements of a set. for all dogs, etc.

--def friendlyDogs: Set Dog :=
--  fun d: Dog → Friendly d

inductive Dog where
| dog1
| dog2
| dog3
| dog4
| dog5

def Friendly (d: Dog): Prop :=
match d with
  | Dog.dog1 => true
  | Dog.dog2 => false
  | Dog.dog3 => true
  | Dog.dog4 => true
  | Dog.dog5 => false

def Friendly' (d: Dog): Prop :=
  d = Dog.dog1 ∨ d = Dog.dog5

-- theorem D1: ¬ Friendly Dog.dog2 :=
-- match h with
-- |

theorem dog1IsFriendly : Friendly' Dog.dog1 :=
  -- Or.inl ⟨Eq.refl⟩
  Or.inl rfl

theorem dog1IsFriendly' : Friendly Dog.dog1 :=
  rfl


theorem BNotFriendly : ¬ (Friendly' Dog.dog2) :=
  fun (h: Friendly' Dog.dog2) =>
    match h with
    | Or.inl a => nomatch a -- Dog.dog1 and Dog.dog2 are different constructors, so they can't be equal ever
    | Or.inr b => nomatch b

-- theorem BNotFriendly' : ¬ (Friendly Dog.dog2) := -- id have to see how to do this. it's already reduced to true and false


def White (d : Dog) := d = Dog.dog1 ∨ d = Dog.dog3

def friendlyAndWhite (d : Dog) := Friendly' d ∧ White d

theorem AIsWhite : White Dog.dog1 :=
  Or.inl rfl

example: Friendly Dog.dog1 ∧ White Dog.dog1 :=
  And.intro dog1IsFriendly' AIsWhite
