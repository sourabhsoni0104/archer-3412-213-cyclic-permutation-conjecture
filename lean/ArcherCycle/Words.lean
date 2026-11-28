module

public import Std
/-! Subsequence lemmas for 3412. The split enumerates all ways four picked
letters can lie across a cut. The insertion lemma isolates the new
occurrences that use the last letter. -/

@[expose] public section

namespace Archer
open List
abbrev Word := List Nat

private theorem cuts_cons (a : Nat) (s : Word) (F : Word → Word → Prop) :
    (∃ u v, a :: s = u ++ v ∧ F u v) ↔
      F [] (a :: s) ∨ ∃ u v, s = u ++ v ∧ F (a :: u) v := by
  constructor
  · rintro ⟨(_ | ⟨b,u⟩), v, e, h⟩
    · exact .inl (by simpa [e] using h)
    · simp only [cons_append, cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact .inr ⟨u, v, e, h⟩
  · rintro (h | ⟨u,v,e,h⟩)
    · exact ⟨[], _, rfl, h⟩
    · exact ⟨a :: u, v, by simp [e], h⟩

private theorem cuts_nil (F : Word → Word → Prop) :
    (∃ u v, ([] : Word) = u ++ v ∧ F u v) ↔ F [] [] := by
  simp [and_assoc]

-- Fixed-length subsequences can cross a concatenation in just these ways.
theorem split2 (x y : Word) (a b : Nat) :
    [a,b] <+ x ++ y ↔ [a,b] <+ x ∨ a ∈ x ∧ b ∈ y ∨ [a,b] <+ y := by
  simp only [sublist_append_iff, cuts_cons, cuts_nil, nil_sublist, singleton_sublist,
    true_and, and_true]
  grind only

theorem split3 (x y : Word) (a b c : Nat) :
    [a,b,c] <+ x ++ y ↔ [a,b,c] <+ x ∨ [a,b] <+ x ∧ c ∈ y ∨
    a ∈ x ∧ [b,c] <+ y ∨ [a,b,c] <+ y := by
  simp only [sublist_append_iff, cuts_cons, cuts_nil, nil_sublist, singleton_sublist,
    true_and, and_true]
  grind only

theorem split4 (x y : Word) (a b c d : Nat) :
    [a,b,c,d] <+ x ++ y ↔ [a,b,c,d] <+ x ∨ [a,b,c] <+ x ∧ d ∈ y ∨
      [a,b] <+ x ∧ [c,d] <+ y ∨ a ∈ x ∧ [b,c,d] <+ y ∨ [a,b,c,d] <+ y := by
  simp only [sublist_append_iff, cuts_cons, cuts_nil, nil_sublist, singleton_sublist,
    true_and, and_true]
  grind only

def Avoid (w : Word) : Prop :=
  ∀ a b c d, c < d → d < a → a < b → ¬ [a,b,c,d] <+ w

def Prefix (w : Word) (t : Nat) : Prop :=
  ∀ a b, a < b → ¬ [a,b,t] <+ w

theorem mem2 {a b : Nat} {w : Word} (h : [a,b] <+ w) : a ∈ w ∧ b ∈ w :=
  ⟨h.subset (by simp), h.subset (by simp)⟩
theorem mem3 {a b c : Nat} {w : Word} (h : [a,b,c] <+ w) : a ∈ w ∧ b ∈ w ∧ c ∈ w :=
  ⟨h.subset (by simp), h.subset (by simp), h.subset (by simp)⟩

theorem avoid_mono {u w : Word} (hs : u <+ w) (h : Avoid w) : Avoid u :=
  fun a b c d h₁ h₂ h₃ bad => h a b c d h₁ h₂ h₃ (bad.trans hs)

theorem avoid_blocks (x y : Word) (j t : Nat)
    (hx : ∀ z ∈ x, z ≤ j) (hy : ∀ z ∈ y, z = t ∨ j < z) (ht : t ∈ y) :
    Avoid (x ++ y) ↔ Avoid (x ++ [t]) ∧ Avoid y := by
  constructor
  · intro h
    exact ⟨avoid_mono ((Sublist.refl x).append (singleton_sublist.mpr ht)) h,
      avoid_mono (sublist_append_right x y) h⟩
  · rintro ⟨hl, hr⟩ a b c d hcd hda hab hs
    rcases (split4 ..).mp hs with s | ⟨s,hd⟩ | ⟨s,u⟩ | ⟨ha,u⟩ | s
    · exact hl a b c d hcd hda hab ((split4 ..).mpr (.inl s))
    · have e : d = t := by grind only [→ mem3]
      exact hl a b c d hcd hda hab ((split4 ..).mpr (.inr (.inl ⟨s, by simp [e]⟩)))
    · grind only [→ mem2]
    · grind only [→ mem3]
    · exact hr a b c d hcd hda hab s

theorem four_snoc (x : Word) (a b c d j : Nat) :
    [a,b,c,d] <+ x ++ [j] ↔ [a,b,c,d] <+ x ∨ [a,b,c] <+ x ∧ d = j := by
  simp [split4, sublist_cons_iff]

theorem three_snoc (x : Word) (a b c j : Nat) :
    [a,b,c] <+ x ++ [j] ↔ [a,b,c] <+ x ∨ [a,b] <+ x ∧ c = j := by
  simp [split3, sublist_cons_iff]

theorem four_cons (x : Word) (a b c d j : Nat) :
    [a,b,c,d] <+ j :: x ↔ [a,b,c,d] <+ x ∨ a = j ∧ [b,c,d] <+ x := by
  simp [sublist_cons_iff, and_assoc]

theorem three_cons (x : Word) (a b c j : Nat) :
    [a,b,c] <+ j :: x ↔ [a,b,c] <+ x ∨ a = j ∧ [b,c] <+ x := by
  simp [sublist_cons_iff, and_assoc]

theorem avoid_max (w : Word) (n : Nat) (hw : ∀ z ∈ w, z ≤ n) :
    Avoid (n :: w) ↔ Avoid w := by
  constructor
  · exact avoid_mono ((Sublist.refl _).cons _)
  · intro h a b c d hcd hda hab hs
    rcases (four_cons ..).mp hs with hs | ⟨rfl, hs⟩
    · exact h a b c d hcd hda hab hs
    · grind only [→ mem3]

theorem prefix_max (w : Word) (t n : Nat) (hw : ∀ z ∈ w, z ≤ n) :
    Prefix (n :: w) t ↔ Prefix w t := by
  constructor
  · intro h a b hab hs
    exact h a b hab (hs.cons _)
  · intro h a b hab hs
    rcases (three_cons ..).mp hs with hs | ⟨rfl, hs⟩
    · exact h a b hab hs
    · grind only [→ mem2]

theorem prefix_append (x y : Word) (t : Nat) (ht : t ∉ y) :
    Prefix (x ++ y) t ↔ Prefix x t := by
  constructor
  · intro h a b hab hs
    exact h a b hab (sublist_append_of_sublist_left hs)
  · intro h a b hab hs
    rcases (split3 ..).mp hs with hs | ⟨_,ht'⟩ | ⟨_,hs⟩ | hs
    · exact h a b hab hs
    · exact ht ht'
    · exact ht (mem2 hs).2
    · exact ht (mem3 hs).2.2

theorem insertion (x y : Word) (j t : Nat)
    (hx : ∀ z ∈ x, z < j) (htj : t < j)
    (hy : ∀ z ∈ y, z = t ∨ j < z) (ht : t ∈ y) (nd : y.Nodup) :
    Avoid ((x ++ y) ++ [j]) ↔ (Avoid (x ++ [t]) ∧ Avoid y) ∧ Prefix y t := by
  have blocks := avoid_blocks x y j t (fun z hz => Nat.le_of_lt (hx z hz)) hy ht
  constructor
  · intro h
    refine ⟨blocks.mp (avoid_mono (sublist_append_left _ _) h), ?_⟩
    intro a b hab hs
    have hja : j < a := by
      have ha := hy a (mem3 hs).1
      rcases ha with rfl | ha
      · -- The minimum occurs only once, which is needed here.
        have clean := nd.sublist hs
        simp at clean
      · exact ha
    exact h a b t j htj hja hab ((four_snoc ..).mpr (.inr
      ⟨sublist_append_of_sublist_right hs, rfl⟩))
  · rintro ⟨h, hp⟩ a b c d hcd hda hab hs
    rcases (four_snoc ..).mp hs with s | ⟨s,rfl⟩
    · exact blocks.mpr h a b c d hcd hda hab s
    · rcases (split3 ..).mp s with s | ⟨s,_⟩ | ⟨ha,_⟩ | s
      · grind only [→ mem3]
      · grind only [→ mem2]
      · grind only
      · have ec : c = t := by grind only [→ mem3]
        exact hp a b hab (ec ▸ s)



private theorem map_cons_witness (f : Nat → Nat) (a : Nat) (s : Word) (F : Word → Prop) :
    (∃ w, F w ∧ a :: s = w.map f) ↔ ∃ i, a = f i ∧ ∃ u, F (i :: u) ∧ s = u.map f := by
  constructor
  · rintro ⟨(_ | ⟨i,u⟩), h, eq⟩
    · contradiction
    · simp at eq
      exact ⟨i, eq.1, u, h, eq.2⟩
  · rintro ⟨i,rfl,u,h,rfl⟩
    exact ⟨_,h,rfl⟩
private theorem map_nil_witness (f : Nat → Nat) (F : Word → Prop) :
    (∃ w, F w ∧ ([] : Word) = w.map f) ↔ F [] := by simp

theorem avoid_map (f : Nat → Nat) (hf : ∀ a b, f a < f b ↔ a < b) (w : Word) :
    Avoid (w.map f) ↔ Avoid w := by
  constructor
  · intro h a b c d hcd hda hab hs
    exact h _ _ _ _ ((hf ..).2 hcd) ((hf ..).2 hda) ((hf ..).2 hab) (hs.map f)
  · intro h a b c d hcd hda hab hs
    simp only [sublist_map_iff, map_cons_witness, map_nil_witness] at hs
    obtain ⟨a',rfl,b',rfl,c',rfl,d',rfl,hs⟩ := hs
    exact h _ _ _ _ ((hf ..).1 hcd) ((hf ..).1 hda) ((hf ..).1 hab) hs

theorem prefix_map (f : Nat → Nat) (hf : ∀ a b, f a < f b ↔ a < b) (w : Word) (t : Nat) :
    Prefix (w.map f) (f t) ↔ Prefix w t := by
  constructor
  · intro h a b hab hs
    exact h _ _ ((hf ..).2 hab) (hs.map f)
  · intro h a b hab hs
    simp only [sublist_map_iff, map_cons_witness, map_nil_witness] at hs
    obtain ⟨a',rfl,b',rfl,c',hc,hs⟩ := hs
    have : t = c' := by
      have := hf t c'
      have := hf c' t
      omega
    subst c'
    exact h _ _ ((hf ..).1 hab) hs


end Archer
