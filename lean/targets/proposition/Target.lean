import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev

open Equiv Equiv.Perm

/-- A cycle representative is the largest label in its cycle. -/
def L4HMaoIsCycleMax {n : ℕ} (p : Perm (Fin (n + 1))) (x : Fin (n + 1)) : Prop :=
  ∀ y, p.SameCycle x y → y ≤ x

instance {n : ℕ} (p : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    Decidable (L4HMaoIsCycleMax p x) := by
  unfold L4HMaoIsCycleMax
  infer_instance

/-- The cycle starting at x, including [x] when x is fixed. -/
def L4HMaoCycleWord {n : ℕ} (p : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    List (Fin (n + 1)) :=
  if p x = x then [x] else p.toList x

/-- Flatten the cycles with maxima first, in increasing order of those maxima. -/
def L4HMaoFoataWord {n : ℕ} (p : Perm (Fin (n + 1))) : List (Fin (n + 1)) :=
  ((Finset.univ.filter (L4HMaoIsCycleMax p)).sort (· ≤ ·)).flatMap (L4HMaoCycleWord p)

/-- Reverse positions, then complement the values. -/
def L4HMaoRotation {n : ℕ} (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  (Fin.revPerm.trans p).trans Fin.revPerm

/-- Integer-valued fixed-point indicator. -/
def L4HMaoFix {n : ℕ} (p : Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  if p i = i then 1 else 0

/-- Integer-valued indicator that the full cycle decomposition has one cycle. -/
def L4HMaoOneCycle {n : ℕ} (p : Perm (Fin (n + 1))) : ℤ :=
  letI : DecidableRel (SameCycle.setoid p).r := inferInstanceAs (DecidableRel p.SameCycle)
  if Fintype.card (Quotient (SameCycle.setoid p)) = 1 then 1 else 0

/-- Mao, Table 4, row 9. The reversed Foata word specifies u = F⁻¹(R(F(p))). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p u : Perm (Fin (n + 1))),
    L4HMaoFoataWord u = (L4HMaoFoataWord p).reverse →
    let t := L4HMaoRotation u
    L4HMaoFix p 0 - L4HMaoFix p (Fin.last n) =
      (L4HMaoFix p 0 + L4HMaoOneCycle p) - (L4HMaoFix t 0 + L4HMaoOneCycle t)
