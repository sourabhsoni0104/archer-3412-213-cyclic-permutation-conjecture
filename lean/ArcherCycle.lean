module

public import ArcherCycle.Counting
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-! # The 3412/213 cyclic-permutation conjecture
The coefficient of degree k > 0 counts cycles of size k+1, using the
successor edges and the two literal subsequence tests in ValidCycle.
The main theorem identifies this series with the proposed radical.
-/
@[expose] public section

namespace Archer
open Archer.Tree PowerSeries
noncomputable section
local notation "PS" => PowerSeries ℚ

def familySeries (P : Tree → Prop) : PS := PowerSeries.mk fun n => (count P n : ℚ)

/-- The printed series omits the singleton. Labels are shifted down by one. -/
def cycleSeries : PS :=
  PowerSeries.mk fun n => if n = 0 then 0 else (cycles n : ℚ)

theorem coeff_cycleSeries (n : Nat) : coeff (n+1) cycleSeries = (cycles (n+1) : ℚ) := by
  simp [cycleSeries]

theorem cycleSingleton : cycles 0 = 1 := (cycles_eq _).trans (count_zero _ good_nil)

private theorem node_series (P F G : Tree → Prop) (zero : P .nil)
    (rule : ∀ l h, P (.node l h) ↔ F l ∧ G h) :
    familySeries P = 1 + X * (familySeries F * familySeries G) := by
  ext n
  cases n with
  | zero => simp [familySeries, count_zero P zero]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_mul]
    simp [familySeries, count_node P F G n rule]

private theorem all_series :
    familySeries good = 1 + X * (familySeries Capped * familySeries good) :=
  node_series _ _ _ good_nil good_node

private theorem capped_series :
    familySeries Capped = 1 + X * (familySeries Capped * familySeries WithPrefix) :=
  node_series _ _ _ good_cap_nil good_insert

private theorem prefix_series :
    familySeries WithPrefix + X * familySeries good = familySeries good + X := by
  ext n
  cases n with
  | zero => simp [familySeries, count_zero _ (show WithPrefix .nil from ⟨good_nil,prefix_nil⟩),
                   count_zero _ good_nil]
  | succ n =>
    cases n with
    | zero =>
      have part := partition_count 1
      rw [without_small.2, Nat.add_zero] at part
      simp [familySeries, coeff_succ_X_mul, count_zero _ good_nil, part]
    | succ n =>
      have part := partition_count (n+2)
      rw [without_succ] at part
      simp [familySeries, coeff_succ_X_mul, part, coeff_X]

private theorem shift : cycleSeries = familySeries good - 1 := by
  ext n
  cases n with
  | zero => simp [cycleSeries, familySeries, count_zero _ good_nil]
  | succ n => simp [cycleSeries, familySeries, cycles_eq]

theorem cycle_quadratic :
    cycleSeries = X + 2*X*cycleSeries + X*(1-X)*cycleSeries^2 := by
  let A := familySeries good
  let C := familySeries Capped
  let V := familySeries WithPrefix
  have ha : A = 1 + X*(C*A) := all_series
  have hc : C = 1 + X*(C*V) := capped_series
  have hv : V + X*A = A + X := prefix_series
  have hs : cycleSeries = A-1 := shift
  have fac : X*(C*A) = cycleSeries := by rw [ha] at hs; simpa using hs.symm
  have step : cycleSeries = X*A + X*cycleSeries*V := by
    calc
      cycleSeries = X*(C*A) := fac.symm
      _ = X*((1+X*(C*V))*A) := congrArg (fun z => X*(z*A)) hc
      _ = X*A + X*(X*(C*A))*V := by ring
      _ = _ := by rw [fac]
  have ea : A = 1+cycleSeries := by rw [hs]; ring
  have ev : V = 1+(1-X)*cycleSeries := by
    rw [ea] at hv
    linear_combination hv
  rw [ea, ev] at step
  linear_combination step

/-- A square root is specified by its square and its constant term. -/
def NormalizedRoot (r : PS) : Prop :=
  r^2 = 1 - 4*X + 4*X^3 ∧ constantCoeff r = 1

private def root : PS := 1-2*X-2*X*(1-X)*cycleSeries

private theorem root_spec : NormalizedRoot root := by
  constructor
  · unfold root
    linear_combination -4*X*(1-X) * (cycle_quadratic)
  · simp [root]

theorem unique_normalized_root : ∃! r : PS, NormalizedRoot r := by
  refine ⟨root,root_spec,?_⟩
  intro r hr
  have product : (r-root)*(r+root)=0 := by
    linear_combination hr.1 - root_spec.1
  rcases mul_eq_zero.mp product with h | h
  · exact sub_eq_zero.mp h
  · have eqn := congrArg (constantCoeff (R := ℚ)) h
    simp [map_add,hr.2,root_spec.2] at eqn

/-- The first unnumbered conjecture in §7 of arXiv:2312.05145v2, with
the square root chosen to have constant term one. -/
theorem archer_3412_213 (r : PS) (hr : NormalizedRoot r) :
    cycleSeries = 2*X*(1-2*X+r)⁻¹ := by
  have eqr := unique_normalized_root.unique hr root_spec
  subst r
  have prod : cycleSeries * (1-2*X+root) = 2*X := by
    unfold root
    linear_combination 2 * cycle_quadratic
  have nz : constantCoeff (1-2*X+root) ≠ 0 := by
    simp [root_spec.2]
  calc
    cycleSeries = cycleSeries * ((1-2*X+root) * (1-2*X+root)⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ nz, mul_one]
    _ = _ := by rw [← mul_assoc, prod]

/-- Unconditional form: the normalized root exists and is unique, and it
gives the enumerator of all the doubly avoiding cycles. -/
theorem archer_enumeration :
    (∃! r : PS, NormalizedRoot r) ∧
      ∀ r : PS, NormalizedRoot r → cycleSeries = 2*X*(1-2*X+r)⁻¹ :=
  ⟨unique_normalized_root, archer_3412_213⟩

end
end Archer
#print axioms Archer.archer_enumeration
