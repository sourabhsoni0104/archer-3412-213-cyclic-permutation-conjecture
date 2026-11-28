import Std
namespace Archer
open List
abbrev Word := List Nat

-- Fixed-length subsequences can cross a concatenation in just these ways.
theorem split2 (x y : Word) (a b : Nat) :
    [a,b] <+ x ++ y ↔ [a,b] <+ x ∨ a ∈ x ∧ b ∈ y ∨ [a,b] <+ y := by
  rw [sublist_append_iff]
  simp only [cons_eq_append_iff, nil_eq_append_iff, exists_or, or_and_right,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', nil_sublist,
    singleton_sublist, true_and, and_true]
  grind

theorem split3 (x y : Word) (a b c : Nat) :
    [a,b,c] <+ x ++ y ↔ [a,b,c] <+ x ∨ [a,b] <+ x ∧ c ∈ y ∨
    a ∈ x ∧ [b,c] <+ y ∨ [a,b,c] <+ y := by
  rw [sublist_append_iff]
  simp only [cons_eq_append_iff, nil_eq_append_iff, exists_or, or_and_right,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', nil_sublist,
    singleton_sublist, true_and, and_true]
  grind

theorem split4 (x y : Word) (a b c d : Nat) :
    [a,b,c,d] <+ x ++ y ↔ [a,b,c,d] <+ x ∨ [a,b,c] <+ x ∧ d ∈ y ∨
      [a,b] <+ x ∧ [c,d] <+ y ∨ a ∈ x ∧ [b,c,d] <+ y ∨ [a,b,c,d] <+ y := by
  rw [sublist_append_iff]
  simp only [cons_eq_append_iff, nil_eq_append_iff, exists_or, or_and_right,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', nil_sublist,
    singleton_sublist, true_and, and_true]
  grind
end Archer
