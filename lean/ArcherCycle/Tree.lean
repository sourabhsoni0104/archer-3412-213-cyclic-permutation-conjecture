module

public import ArcherCycle.Words
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Perm.Basic

/-! A binary tree encodes the part of the cycle after its initial minimum.
The pivot label is determined by the size of its low subtree. Reading the
high subtree first gives the cycle order; reading successors by increasing
domain gives the one-line order. -/

@[expose] public section

namespace Archer
open List
inductive Tree where
  | nil
  | node (low high : Tree)
  deriving DecidableEq, Repr

namespace Tree
def size : Tree → Nat
  | nil => 0
  | node l h => l.size + 1 + h.size

def first (t : Tree) (o e : Nat) : Nat :=
  match t with
  | nil => e
  | node l _ => o + l.size + 1

/-- The traversal starts at the pivot, visits the high subtree, then the low subtree. -/
def walk (t : Tree) (o : Nat) : Word :=
  match t with
  | nil => []
  | node l h => let j := o + l.size + 1
                j :: h.walk j ++ l.walk o

/-- Successors in increasing order of the domain vertices. The last vertex of
the traversal returns to the supplied exit. -/
def out (t : Tree) (o e : Nat) : Word :=
  match t with
  | nil => []
  | node l h =>
    let j := o + l.size + 1
    let t₀ := l.first o e
    l.out o e ++ h.first j t₀ :: h.out j t₀

def run (t : Tree) (o e : Nat) := t.first o e :: t.out o e
def one (t : Tree) := t.run 0 0
def good (t : Tree) := Avoid t.one
def decPrefix (t : Tree) := Prefix t.one 0
def cap (t : Tree) := node t nil

def lift (o e : Nat) : Nat → Nat
  | 0 => e
  | k+1 => o + (k+1)

theorem lift_lt (o e : Nat) (he : e ≤ o) (a b : Nat) : lift o e a < lift o e b ↔ a < b := by
  cases a <;> cases b <;> simp [lift] <;> omega

theorem map_first (t : Tree) (u v o e : Nat) :
    lift u v (t.first o e) = t.first (u+o) (lift u v e) := by
  cases t <;> simp [first, lift, Nat.add_assoc]

theorem map_out (t : Tree) (u v o e : Nat) :
    (t.out o e).map (lift u v) = t.out (u+o) (lift u v e) := by
  induction t generalizing o e with
  | nil => rfl
  | node l h il ih =>
    simp [out, il, ih, map_first, Nat.add_assoc]

theorem run_relabel (t : Tree) (o e : Nat) : t.run o e = t.one.map (lift o e) := by
  unfold one run
  rw [map_cons, map_first, map_out]
  simp [lift]

theorem run_perm (t : Tree) (o e : Nat) :
    (t.run o e).Perm (e :: range' (o+1) t.size) := by
  induction t generalizing o e with
  | nil => simp [run, first, out, size]
  | node l h il ih =>
    let j := o+l.size+1
    let z := l.first o e
    change (j :: (l.out o e ++ h.run j z)).Perm _
    have hupper := ih j z
    have lower := il o e
    unfold run at lower
    calc
      _ ~ j :: (l.out o e ++ (z :: range' (j+1) h.size)) :=
        (hupper.append_left _).cons _
      _ ~ j :: ((z :: l.out o e) ++ range' (j+1) h.size) :=
        (perm_middle).cons _
      _ ~ j :: ((e :: range' (o+1) l.size) ++ range' (j+1) h.size) :=
        (lower.append_right _).cons _
      _ ~ e :: (range' (o+1) l.size ++ j :: range' (j+1) h.size) := by
        apply Perm.trans (Perm.swap ..)
        apply Perm.cons
        exact perm_middle.symm
      _ = _ := by
        simp only [size, Nat.add_assoc]
        rw [← range'_append]
        rw [Nat.add_comm 1 h.size, range'_succ]
        simp [j, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem run_mem (t : Tree) (o e z : Nat) :
    z ∈ t.run o e ↔ z = e ∨ (o < z ∧ z ≤ o+t.size) := by
  rw [(run_perm ..).mem_iff]
  simp only [mem_cons, mem_range'_1]
  omega

theorem run_nodup (t : Tree) (o e : Nat) (he : e ≤ o) : (t.run o e).Nodup := by
  apply (run_perm ..).nodup_iff.mpr
  apply nodup_cons.mpr
  exact ⟨fun h => (by have := (mem_range'_1.mp h).1; omega), nodup_range' 1⟩

theorem first_bound (l : Tree) : l.first 0 0 ≤ l.size := by
  have := (run_mem l 0 0 _).1 (mem_cons_self (l := l.out 0 0))
  omega

theorem out_bound (l : Tree) (z : Nat) (hz : z ∈ l.out 0 0) : z ≤ l.size := by
  have := (run_mem l 0 0 _).1 (mem_cons_of_mem _ hz)
  omega

theorem one_node (l h : Tree) :
    (node l h).one = (l.size+1) :: (l.out 0 0 ++ h.run (l.size+1) (l.first 0 0)) := by
  simp [one, run, first, out]

theorem one_cap (l : Tree) :
    l.cap.one = (l.size+1) :: (l.out 0 0 ++ [l.first 0 0]) := by
  simp [cap, one_node, run, first, out]

theorem cap_node (l h : Tree) :
    (node l h).cap.one = ((node l h).size+1) ::
      ((l.out 0 0 ++ h.run (l.size+1) (l.first 0 0)) ++ [l.size+1]) := by
  simp [one_cap, out, run, first]

theorem good_node (l h : Tree) : (node l h).good ↔ l.cap.good ∧ h.good := by
  unfold good
  rw [one_node, one_cap]
  let j := l.size+1
  let z := l.first 0 0
  have hz : z ≤ j := Nat.le_trans l.first_bound (Nat.le_succ _)
  have bounds := avoid_blocks (j :: l.out 0 0) (h.run j z) j z
  have hx : ∀ a ∈ j :: l.out 0 0, a ≤ j := by
    intro a ha
    rcases mem_cons.mp ha with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (out_bound _ _ h) (Nat.le_succ _)
  have hy : ∀ a ∈ h.run j z, a = z ∨ j < a := by
    intro a ha
    rcases (run_mem ..).mp ha with h | h
    · exact .inl h
    · exact .inr h.1
  specialize bounds hx hy ((run_mem ..).mpr (.inl rfl))
  have eu : Avoid (h.run j z) ↔ Avoid h.one := by rw [run_relabel, avoid_map _ (lift_lt _ _ hz)]
  rw [eu] at bounds
  exact bounds

end Tree
end Archer
