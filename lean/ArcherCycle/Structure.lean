module

public import ArcherCycle.Tree
/-! The two decompositions and the decreasing-prefix classification. Capping
a tree inserts a new maximum immediately after the initial cycle minimum.
The three main lemmas correspond to Lemmas 2, 3, and 4 of the typeset note. -/

@[expose] public section

namespace Archer.Tree
open Archer List

private theorem cap_bound (t : Tree) (w : Word) (eqn : t.cap.one = (t.size+1)::w) :
    ∀ z ∈ w, z ≤ t.size+1 := by
  intro z hz
  have hm : z ∈ t.cap.one := eqn ▸ mem_cons_of_mem _ hz
  have := (run_mem t.cap 0 0 z).mp hm
  simp [size, cap] at this
  omega

theorem cap_good (t : Tree) : t.cap.good ↔ Avoid (t.out 0 0 ++ [t.first 0 0]) := by
  unfold good
  rw [one_cap, avoid_max _ _ (cap_bound _ _ (one_cap _))]

theorem cap_prefix (t : Tree) :
    t.cap.decPrefix ↔ Prefix (t.out 0 0 ++ [t.first 0 0]) 0 := by
  unfold decPrefix
  rw [one_cap, prefix_max _ _ _ (cap_bound _ _ (one_cap _))]

theorem good_insert (l h : Tree) :
    (node l h).cap.good ↔ l.cap.good ∧ h.good ∧ h.decPrefix := by
  let j := l.size+1
  let z := l.first 0 0
  have hz : z < j := Nat.lt_succ_of_le l.first_bound
  have hy : ∀ a ∈ h.run j z, a = z ∨ j < a := by
    intro a ha
    exact ((run_mem ..).mp ha).imp id And.left
  have ins := insertion (l.out 0 0) (h.run j z) j z
    (fun a ha => Nat.lt_succ_of_le (out_bound _ _ ha)) hz hy
    ((run_mem ..).mpr (.inl rfl)) (run_nodup _ _ _ (Nat.le_of_lt hz))
  have ea : Avoid (h.run j z) ↔ h.good := by
    rw [run_relabel, avoid_map _ (lift_lt _ _ hz.le)]; rfl
  have ep : Prefix (h.run j z) z ↔ h.decPrefix := by
    rw [run_relabel]
    exact prefix_map _ (lift_lt _ _ hz.le) _ 0
  rw [ea, ep, ← cap_good] at ins
  unfold good at ⊢
  rw [cap_node, avoid_max _ _ (cap_bound _ _ (cap_node ..))]
  exact ins.trans and_assoc

@[simp] theorem good_nil : nil.good := by
  intro a b c d _ _ _ hs
  simp [one, run, first, out, sublist_cons_iff] at hs

@[simp] theorem prefix_nil : nil.decPrefix := by
  intro a b _ hs
  simp [one, run, first, out, sublist_cons_iff] at hs

@[simp] theorem good_cap_nil : nil.cap.good := by
  rw [cap_good]
  intro a b c d _ _ _ hs
  simp [first, out, sublist_cons_iff] at hs

theorem prefix_of_cap_good (t : Tree) (ok : t.cap.good) : t.cap.decPrefix := by
  induction t with
  | nil =>
    rw [cap_prefix]
    intro a b _ hs
    simp [first, out, sublist_cons_iff] at hs
  | node l h il _ =>
    obtain ⟨hl,_,hp⟩ := (good_insert ..).mp ok
    have pl := il hl
    rw [cap_prefix] at pl
    rw [decPrefix, cap_node, prefix_max _ _ _ (cap_bound _ _ (cap_node ..))]
    let j := l.size+1
    let z := l.first 0 0
    change Prefix ((l.out 0 0 ++ h.run j z) ++ [j]) 0
    rw [prefix_append _ [j] _ (by simp [j])]
    cases l with
    | nil =>
      change Prefix (h.run 1 0) 0
      rw [run_relabel]
      exact (prefix_map _ (lift_lt 1 0 (by decide)) _ 0).mpr hp
    | node ll lh =>
      have zpos : 0 < z := by simp [z, first]
      have nozero : 0 ∉ h.run j z := by
        rw [run_mem]; omega
      rw [prefix_append _ _ _ nozero]
      exact (prefix_append _ [z] _ (by simp; omega)).mp pl

theorem prefix_class (l h : Tree) (ok : (node l h).good) :
    (node l h).decPrefix ↔ l ≠ nil ∨ h = nil := by
  have pl := prefix_of_cap_good l ((good_node ..).mp ok).1
  cases l with
  | nil =>
    cases h with
    | nil => simp; exact pl
    | node hl hh =>
      simp only [ne_self_iff_false, reduceCtorEq, or_self, iff_false]
      intro hp
      rw [decPrefix, one_node] at hp
      let k := 1 + hl.size + 1
      have hk : 1 < k := by dsimp [k]; omega
      have hm : 0 ∈ (node hl hh).run 1 0 := (run_mem ..).mpr (.inl rfl)
      change 0 ∈ k :: (node hl hh).out 1 0 at hm
      have ht : 0 ∈ (node hl hh).out 1 0 := by
        rcases mem_cons.mp hm with e | h
        · omega
        · exact h
      exact hp 1 k hk (((singleton_sublist.mpr ht).cons_cons k).cons_cons 1)
  | node ll lh =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_or, iff_true]
    let l := node ll lh
    let j := l.size+1
    let z := l.first 0 0
    have hz : 0 < z := by simp [z, l, first]
    have h0 : 0 ∉ h.run j z := by rw [run_mem]; omega
    rw [decPrefix, one_node]
    change Prefix ((j :: l.out 0 0) ++ h.run j z) 0
    rw [prefix_append _ _ _ h0]
    change Prefix l.cap.one 0 at pl
    rw [one_cap] at pl
    exact (prefix_append (j :: l.out 0 0) [z] _ (by simp; omega)).mp pl
end Archer.Tree
