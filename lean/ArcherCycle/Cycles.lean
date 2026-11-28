module

public import ArcherCycle.Structure
/-! Equivalence with the original permutation question. The proof splits an
arbitrary 213-avoiding permutation of an interval at its first letter,
recovers a unique tree, and identifies its one-line word by directed edges. -/

@[expose] public section

namespace Archer
open List

/-- Classical 213 avoidance on a word, with no adjacency condition. -/
def Avoid213 (w : Word) : Prop :=
  ∀ a b c, b < a → a < c → ¬ [a,b,c] <+ w

theorem avoid213_mono {u w : Word} (hs : u <+ w) (h : Avoid213 w) : Avoid213 u :=
  fun a b c hba hac bad => h a b c hba hac (bad.trans hs)

theorem avoid213_zero (w : Word) : Avoid213 (0 :: w) ↔ Avoid213 w := by
  constructor
  · exact avoid213_mono ((Sublist.refl _).cons _)
  · intro h a b c hba hac hs
    rcases (three_cons ..).mp hs with h' | ⟨rfl,_⟩
    · exact h _ _ _ hba hac h'
    · omega

theorem pivot_avoids {p : Nat} {hi lo : Word}
    (hh : ∀ z ∈ hi, p < z) (hl : ∀ z ∈ lo, z < p)
    (ah : Avoid213 hi) (al : Avoid213 lo) : Avoid213 (p :: (hi ++ lo)) := by
  intro a b c hba hac s
  rcases (three_cons ..).mp s with s | ⟨ea,ss⟩
  · rcases (split3 ..).mp s with s | ⟨s,hm⟩ | ⟨hm,s⟩ | s
    · exact ah _ _ _ hba hac s
    · grind only [→ mem2]
    · grind only [→ mem2]
    · exact al _ _ _ hba hac s
  · rcases (split2 ..).mp ss with s | ⟨_,_⟩ | s
    · grind only [→ mem2]
    · grind only
    · grind only [→ mem2]

theorem split_pivot (w : Word) (p : Nat) (hp : p ∉ w)
    (ha : ∀ b c, b < p → p < c → ¬ [b,c] <+ w) :
    w = w.filter (p < ·) ++ w.filter (· < p) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hne : a ≠ p := by rintro rfl; exact hp (by simp)
    have eqw := ih (fun h => hp (by simp [h]))
      (fun b c hb hc hs => ha b c hb hc (hs.cons _))
    by_cases h : p < a
    · simp [h, show ¬ a < p by omega, eqw.symm]
    · have below : w.filter (p < ·) = [] := by
        apply filter_eq_nil_iff.mpr
        intro c hc
        simp only [decide_eq_true_eq]
        intro hpc
        exact ha a c (by omega) hpc ((singleton_sublist.mpr hc).cons_cons a)
      simp [h, show a < p by omega, below] at eqw ⊢
      exact eqw

namespace Tree

theorem range_split (o a b : Nat) :
    range' (o+1) (a+1+b) = range' (o+1) a ++ (o+a+1) :: range' (o+a+1+1) b := by
  rw [show a+1+b = a+(b+1) by omega, ← range'_append, range'_succ]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem walk_perm (t : Tree) (o : Nat) : (t.walk o).Perm (range' (o+1) t.size) := by
  induction t generalizing o with
  | nil => simp [walk, size]
  | node l h il ih =>
    simp only [walk, size, range_split]
    exact ((perm_append_comm.trans ((il o).append (ih _))).cons _).trans perm_middle.symm

@[simp] theorem walk_length (t : Tree) (o : Nat) : (t.walk o).length = t.size := by
  simpa using (walk_perm t o).length_eq

theorem walk_mem (t : Tree) (o z : Nat) :
    z ∈ t.walk o ↔ o < z ∧ z ≤ o+t.size := by
  rw [(walk_perm ..).mem_iff, mem_range'_1]
  omega

theorem walk_avoids (t : Tree) (o : Nat) : Avoid213 (t.walk o) := by
  induction t generalizing o with
  | nil => simp [walk, Avoid213]
  | node l h il ih =>
    apply pivot_avoids _ _ (ih _) (il _)
    · intro z hz; exact ((walk_mem ..).mp hz).1
    · intro z hz; have := ((walk_mem ..).mp hz).2; omega

theorem walk_inj (t u : Tree) (o : Nat) (he : t.walk o = u.walk o) : t = u := by
  induction t generalizing u o with
  | nil => cases u <;> simp_all [walk]
  | node l h il ih =>
    cases u with
    | nil => simp [walk] at he
    | node l' h' =>
      change (_ :: (_ ++ _)) = (_ :: (_ ++ _)) at he
      rw [cons.injEq] at he
      obtain ⟨ej, e⟩ := he
      have el : l.size = l'.size := by omega
      rw [← ej] at e
      have eh := congrArg List.length e
      simp only [length_append, walk_length] at eh
      have len : (h.walk (o+l.size+1)).length = (h'.walk (o+l.size+1)).length := by
        simp; omega
      have halves := List.append_inj e len
      rw [il l' o halves.2, ih h' _ halves.1]

theorem exists_walk (n o : Nat) (w : Word) (perm : w.Perm (range' (o+1) n))
    (ha : Avoid213 w) : ∃ t : Tree, t.size = n ∧ t.walk o = w := by
  induction n using Nat.strong_induction_on generalizing w o with
  | ind n ih =>
    cases w with
    | nil =>
      have len := perm.length_eq
      simp at len
      exact ⟨nil, by simpa [size] using len, rfl⟩
    | cons p w =>
      have nd := perm.nodup_iff.mpr (nodup_range' 1)
      obtain ⟨hp,nd⟩ := nodup_cons.mp nd
      have pm := perm.mem_iff.mp (mem_cons_self (a := p) (l := w))
      rw [mem_range'_1] at pm
      let lo := w.filter (· < p)
      let hi := w.filter (p < ·)
      have eqw : w = hi ++ lo := split_pivot w p hp
        (fun b c hb hc s => ha p b c hb hc (s.cons_cons p))
      let a := p - (o+1)
      let b := o+n-p
      have pivot : o+a+1 = p := by dsimp [a]; omega
      have total : a+1+b = n := by dsimp [a,b]; omega
      have mh (z : Nat) := perm.mem_iff (a := z)
      simp only [mem_cons, mem_range'_1] at mh
      have pl : lo.Perm (range' (o+1) a) := by
        apply (perm_ext_iff_of_nodup (nd.filter _) (nodup_range' 1)).mpr
        intro z
        simp only [mem_filter, decide_eq_true_eq, mem_range'_1]
        specialize mh z
        constructor <;> intro hy <;> (first | omega | grind only)
      have ph : hi.Perm (range' (p+1) b) := by
        apply (perm_ext_iff_of_nodup (nd.filter _) (nodup_range' 1)).mpr
        intro z
        simp only [mem_filter, decide_eq_true_eq, mem_range'_1]
        specialize mh z
        constructor <;> intro hy <;> (first | omega | grind only)
      have ha' := avoid213_mono ((Sublist.refl w).cons p) ha
      obtain ⟨l,sl,wl⟩ := ih a (by omega) o lo pl (avoid213_mono (filter_sublist ..) ha')
      obtain ⟨h,sh,wh⟩ := ih b (by omega) p hi ph (avoid213_mono (filter_sublist ..) ha')
      exact ⟨node l h, by simp [size, sl, sh, total], by simp [walk, sl, pivot, wl, wh, ← eqw]⟩

end Tree

/-- Directed edges of a path read in traversal order; its last point maps to e. -/
def edges : Word → Nat → List (Nat × Nat)
  | [], _ => []
  | a :: s, e => (a, s.headD e) :: edges s e

theorem edges_append (x y : Word) (e : Nat) :
    edges (x ++ y) e = edges x (y.headD e) ++ edges y e := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    simp only [cons_append, edges, ih, cons.injEq, and_true]
    cases xs <;> rfl

namespace Tree
theorem head_walk (t : Tree) (o e : Nat) : (t.walk o).headD e = t.first o e := by
  cases t <;> rfl

theorem out_length (t : Tree) (o e : Nat) : (t.out o e).length = t.size := by
  have h := (run_perm t o e).length_eq
  simpa [run] using h

theorem sorted_edges (t : Tree) (o e : Nat) :
    ((range' (o+1) t.size).zip (t.out o e)).Perm (edges (t.walk o) e) := by
  induction t generalizing o e with
  | nil => rfl
  | node l h il ih =>
    let j := o+l.size+1
    let z := l.first o e
    simp only [size, range_split, out, walk, edges, edges_append, head_walk]
    rw [zip_append (by simp [out_length]), zip_cons_cons]
    have head : ((h.walk j ++ l.walk o).headD e) = h.first j z := by
      cases h with
      | nil => exact head_walk ..
      | node => rfl
    simp only [head, j, z] at *
    exact (((il o e).append_cons _ (ih j z)).trans perm_middle).trans
      (perm_append_comm.cons _)

theorem cycle_edges (t : Tree) :
    ((0 :: range' 1 t.size).zip t.one).Perm (edges (0 :: t.walk 0) 0) := by
  simp only [one, run, edges, head_walk, zip_cons_cons]
  exact (sorted_edges ..).cons _

theorem zip_unique (keys p q : Word) (nd : keys.Nodup) (hp : p.length = keys.length)
    (hq : q.length = keys.length) (he : (keys.zip p).Perm (keys.zip q)) : p = q := by
  induction keys generalizing p q with
  | nil => simp_all
  | cons k keys ih =>
    cases p with
    | nil => simp at hp
    | cons x xs =>
      cases q with
      | nil => simp at hq
      | cons y ys =>
        simp only [zip_cons_cons] at he
        have hm := he.mem_iff.mp (mem_cons_self (a := (k,x)) (l := keys.zip xs))
        rcases mem_cons.mp hm with e | e
        · have xy := congrArg Prod.snd e
          change x = y at xy
          subst y
          exact congrArg (x :: ·) (ih xs ys (nodup_cons.mp nd).2
            (Nat.succ.inj hp) (Nat.succ.inj hq) (Perm.cons_inv he))
        · exact False.elim ((nodup_cons.mp nd).1 (of_mem_zip e).1)
end Tree

/-- Direct cycle-word definition. Labels are 0,...,n; the initial 0 is
implicit in w. The list p gives the successors in increasing domain order. -/
def ValidCycle (n : Nat) (w : Word) : Prop :=
  w.Perm (range' 1 n) ∧ Avoid213 (0 :: w) ∧
    ∃ p : Word, p.length = n+1 ∧ ((0 :: range' 1 n).zip p).Perm (edges (0 :: w) 0) ∧ Avoid p

theorem valid_walk (t : Tree) : ValidCycle t.size (t.walk 0) ↔ t.good := by
  constructor
  · rintro ⟨_,_,p,hp,he,ha⟩
    have eqp := Tree.zip_unique _ p t.one
      (nodup_cons.mpr ⟨by simp, nodup_range' 1⟩)
      (by simpa using hp) (by simp [Tree.one, Tree.run, Tree.out_length])
      (he.trans t.cycle_edges.symm)
    change Avoid t.one
    rwa [← eqp]
  · intro h
    exact ⟨t.walk_perm 0, (avoid213_zero _).mpr (t.walk_avoids 0),
      t.one, by simp [Tree.one, Tree.run, Tree.out_length], t.cycle_edges, h⟩

theorem valid_iff_tree {n : Nat} {w : Word} :
    ValidCycle n w ↔ ∃ t : Tree, t.size = n ∧ t.walk 0 = w ∧ t.good := by
  constructor
  · intro h
    obtain ⟨t,rfl,rfl⟩ := Tree.exists_walk n 0 w h.1 ((avoid213_zero _).mp h.2.1)
    exact ⟨t,rfl,rfl,(valid_walk t).mp h⟩
  · rintro ⟨t,rfl,rfl,h⟩
    exact (valid_walk t).mpr h
end Archer
