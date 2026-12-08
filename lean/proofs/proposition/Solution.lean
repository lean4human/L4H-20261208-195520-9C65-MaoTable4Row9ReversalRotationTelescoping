-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

open Equiv
open D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
open D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

private theorem l4hMaoFoataWord_eq_ofFn {n : ℕ} (p : Perm (Fin (n + 1))) :
    L4HMaoFoataWord p = List.ofFn (fun i => foataForward p i) := by
  have hmax :
      ((Finset.univ.filter (L4HMaoIsCycleMax p)).sort (· ≤ ·)) = cycleMaxima p := by
    unfold cycleMaxima
    congr 1
    ext x
    simp [L4HMaoIsCycleMax, IsCycleMax]
  have hword : L4HMaoFoataWord p = canonicalWord p := by
    unfold L4HMaoFoataWord canonicalWord
    rw [hmax]
    rfl
  rw [hword]
  apply List.ext_getElem
  · simp [length_canonicalWord]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem l4hMaoReverse_ofFn {n : ℕ} (w : Perm (Fin (n + 1))) :
    (List.ofFn (fun i => w i)).reverse = List.ofFn (fun i => reversal w i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    change w _ = w ((⟨i, by simpa only [List.length_ofFn] using hj⟩ : Fin (n + 1)).rev)
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]

private theorem l4hMaoReversedWord_iff {n : ℕ} (p u : Perm (Fin (n + 1))) :
    L4HMaoFoataWord u = (L4HMaoFoataWord p).reverse ↔
      u = foataInverse (reversal (foataForward p)) := by
  rw [l4hMaoFoataWord_eq_ofFn u, l4hMaoFoataWord_eq_ofFn p, l4hMaoReverse_ofFn]
  constructor
  · intro h
    have hforward : foataForward u = reversal (foataForward p) :=
      Equiv.ext (congrFun (List.ofFn_injective h))
    rw [← hforward, foataInverse_foataForward]
  · rintro rfl
    rw [foataForward_foataInverse]

theorem wishpool_solution : wishpool_target_prop := by
  intro n p u h
  have hu := (l4hMaoReversedWord_iff p u).mp h
  subst u
  exact table4_row9 p
