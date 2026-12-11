import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let evenSums : Finset ℝ → Finset ℝ :=
    fun B => (B.powerset.filter (fun T => Even T.card)).image
      (fun T => T.sum (fun b => b))
  exact
    ∀ (n : ℕ) (B D : Finset ℝ),
      2 ≤ n → Even n →
      B.card = n + 1 → D.card = n + 1 →
      (evenSums B).card = 2 ^ n →
      (evenSums D).card = 2 ^ n →
      evenSums B = evenSums D → B = D
