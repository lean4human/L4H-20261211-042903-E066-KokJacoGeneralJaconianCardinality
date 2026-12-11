import Mathlib

def wishpool_target_prop : Prop :=
  ∀ a n : ℕ, 0 < a → 0 < n →
    let endpointTable : ℕ → Array ℕ :=
      Nat.rec (motive := fun _ => Array ℕ) (List.toArray [0])
        (fun m table =>
          let i := m + 1
          let indegree := ((Finset.Ico 1 i).filter fun j => i ≤ table[j]!).card
          table.push ((a + 1) * i - indegree))
    let table := endpointTable n
    let labels := Finset.Icc 1 n
    let degree := fun i : ℕ =>
      ((labels.filter fun j => j < i ∧ i ≤ table[j]!).card) +
        ((labels.filter fun j => i < j ∧ j ≤ table[i]!).card)
    let maximumDegree := labels.sup degree
    let parameter : ℝ := a
    let alpha := (Real.sqrt (parameter ^ 2 + 4) - parameter) / 2
    let c := fun i : ℕ => (⌊(i : ℝ) * alpha + 1 / (1 + alpha)⌋ : ℤ).toNat
    let q := c (c n)
    let d := n - q
    let lower := max 1 ((d + (a - 1)) / a)
    let upper := min n (a * q + c q)
    (labels.filter fun i => degree i = maximumDegree).card = upper + 1 - lower
