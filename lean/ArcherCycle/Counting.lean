module

public import ArcherCycle.Cycles
public import Mathlib.Data.List.Permutation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
/-! Cardinalities of the genuine finite cycle and tree families. A tree of
positive size corresponds to a pair of subtrees whose sizes add to one less.
The dependent sum over these cuts gives the Cauchy product of the counts. -/

@[expose] public section

namespace Archer
open Archer.Tree List
abbrev Family (P : Tree → Prop) (n : Nat) := {t : Tree // t.size = n ∧ P t}

instance (P : Tree → Prop) (n : Nat) : Finite (Family P n) := by
  let pool := (range' 1 n).permutations.toFinset
  let f (t : Family P n) : pool := ⟨t.1.walk 0, by
    simp only [pool, List.mem_toFinset, List.mem_permutations]
    simpa [t.2.1] using t.1.walk_perm 0⟩
  apply Finite.of_injective f
  intro x y e
  exact Subtype.ext (Tree.walk_inj _ _ _ (congrArg Subtype.val e))

noncomputable def count (P : Tree → Prop) (n : Nat) := Nat.card (Family P n)
noncomputable def cycles (n : Nat) := Nat.card {w : Word // ValidCycle n w}

theorem cycles_eq (n : Nat) : cycles n = count Tree.good n := by
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective (fun (t : Family Tree.good n) =>
    (⟨t.1.walk 0, valid_iff_tree.mpr ⟨t.1,t.2.1,rfl,t.2.2⟩⟩ : {w // ValidCycle n w}))
  constructor
  · intro a b e
    exact Subtype.ext (Tree.walk_inj _ _ _ (congrArg Subtype.val e))
  · rintro ⟨w,hw⟩
    obtain ⟨t,s,rfl,g⟩ := valid_iff_tree.mp hw
    exact ⟨⟨t,s,g⟩,rfl⟩

theorem count_zero (P : Tree → Prop) (h : P Tree.nil) : count P 0 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩, ⟨⟨Tree.nil,rfl,h⟩⟩⟩
  have zero (t : Family P 0) : t.1 = .nil := by
    rcases t with ⟨(_ | ⟨l,r⟩),s,v⟩
    · rfl
    · simp [Tree.size] at s
  exact Subtype.ext ((zero x).trans (zero y).symm)

private abbrev Cuts (n : Nat) := ↥(Finset.antidiagonal n)
private abbrev Pieces (F G : Tree → Prop) (n : Nat) :=
  (Σ k : Cuts n, Family F k.1.1 × Family G k.1.2)

private def splitEquiv (P F G : Tree → Prop) (n : Nat)
    (rule : ∀ l h, P (.node l h) ↔ F l ∧ G h) :
    Family P (n+1) ≃ Pieces F G n where
  toFun
    | ⟨.nil, eqn, _⟩ => False.elim (by simp [Tree.size] at eqn)
    | ⟨.node l h, eqn, ok⟩ =>
      ⟨⟨(l.size,h.size), Finset.mem_antidiagonal.mpr (by simp [Tree.size] at eqn; omega)⟩,
       ⟨l,rfl,((rule ..).mp ok).1⟩, ⟨h,rfl,((rule ..).mp ok).2⟩⟩
  invFun
    | ⟨⟨(i,j),cut⟩,⟨l,sl,fl⟩,⟨h,sh,gh⟩⟩ =>
      ⟨.node l h, by have := Finset.mem_antidiagonal.mp cut; simp [Tree.size,sl,sh]; omega,
       (rule ..).mpr ⟨fl,gh⟩⟩
  left_inv
    | ⟨.nil, eqn, _⟩ => False.elim (by simp [Tree.size] at eqn)
    | ⟨.node _ _, _, _⟩ => rfl
  right_inv
    | ⟨⟨(i,j),_⟩,⟨l,sl,_⟩,⟨h,sh,_⟩⟩ => by
      change l.size = i at sl
      change h.size = j at sh
      subst i; subst j; rfl

theorem count_node (P F G : Tree → Prop) (n : Nat)
    (rule : ∀ l h, P (.node l h) ↔ F l ∧ G h) :
    count P (n+1) = ∑ k ∈ Finset.antidiagonal n, count F k.1 * count G k.2 := by
  classical
  unfold count
  rw [Nat.card_congr (splitEquiv P F G n rule), Nat.card_sigma]
  simp only [Nat.card_prod, Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun k : ℕ × ℕ => Nat.card (Family F k.1) * Nat.card (Family G k.2))

abbrev Capped (t : Tree) := t.cap.good
abbrev WithPrefix (t : Tree) := t.good ∧ t.decPrefix
abbrev WithoutPrefix (t : Tree) := t.good ∧ ¬ t.decPrefix

theorem partition_count (n : Nat) :
    count good n = count WithPrefix n + count WithoutPrefix n := by
  classical
  unfold count
  rw [← Nat.card_sum]
  apply Nat.card_congr
  exact {
    toFun := fun t => if hp : t.1.decPrefix then .inl ⟨t.1,t.2.1,t.2.2,hp⟩
                      else .inr ⟨t.1,t.2.1,t.2.2,hp⟩
    invFun := fun s => match s with
      | .inl t => ⟨t.1,t.2.1,t.2.2.1⟩
      | .inr t => ⟨t.1,t.2.1,t.2.2.1⟩
    left_inv := fun t => by by_cases h : t.1.decPrefix <;> simp [h]
    right_inv := fun s => by cases s with
      | inl t => simp [t.2.2.2]
      | inr t => simp [t.2.2.2] }

private theorem without_iff (l h : Tree) :
    WithoutPrefix (.node l h) ↔ l = .nil ∧ h ≠ .nil ∧ h.good := by
  constructor
  · rintro ⟨ok,bad⟩
    have := (prefix_class l h ok).not.mp bad
    exact ⟨by tauto, by tauto, ((good_node ..).mp ok).2⟩
  · rintro ⟨rfl,ne,hh⟩
    have ok := (good_node .nil h).mpr ⟨good_cap_nil,hh⟩
    exact ⟨ok, fun hp => by simpa [ne] using (prefix_class _ _ ok).mp hp⟩

theorem without_small : count WithoutPrefix 0 = 0 ∧ count WithoutPrefix 1 = 0 := by
  constructor <;> refine @Nat.card_of_isEmpty _ ?_ <;> constructor
  · rintro ⟨(_ | ⟨l,h⟩),s,g,b⟩
    · exact b prefix_nil
    · simp [size] at s
  · rintro ⟨(_ | ⟨l,h⟩),s,b⟩
    · simp [size] at s
    · obtain ⟨rfl,hn,_⟩ := (without_iff l h).mp b
      cases h <;> simp_all [size]

theorem without_succ (n : Nat) : count WithoutPrefix (n+2) = count good (n+1) := by
  apply Nat.card_congr
  let add (t : Family good (n+1)) : Family WithoutPrefix (n+2) :=
    ⟨.node .nil t.1, by simp [size,t.2.1]; omega,
      (without_iff ..).mpr ⟨rfl, by intro e; have := t.2.1; rw [e] at this; simp [size] at this, t.2.2⟩⟩
  apply Equiv.symm
  apply Equiv.ofBijective add
  constructor
  · intro t u eqn
    exact Subtype.ext (Tree.node.inj (congrArg Subtype.val eqn)).2
  · rintro ⟨(_ | ⟨l,h⟩),s,b⟩
    · simp [size] at s
    · obtain ⟨rfl,_,g⟩ := (without_iff l h).mp b
      exact ⟨⟨h, by simp [size] at s; omega,g⟩,rfl⟩
end Archer
