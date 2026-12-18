import Mathlib

abbrev LewisWon43Cell (n : ℕ) := Fin n × Fin n

def LewisWon43SameAcross {n : ℕ} (W : Finset (LewisWon43Cell n))
    (c d : LewisWon43Cell n) : Prop :=
  c.1 = d.1 ∧ ∀ j : Fin n, min c.2 d.2 ≤ j → j ≤ max c.2 d.2 → (c.1, j) ∈ W

def LewisWon43SameDown {n : ℕ} (W : Finset (LewisWon43Cell n))
    (c d : LewisWon43Cell n) : Prop :=
  c.2 = d.2 ∧ ∀ i : Fin n, min c.1 d.1 ≤ i → i ≤ max c.1 d.1 → (i, c.2) ∈ W

/-- Each maximal horizontal and vertical white run contains exactly one rook. -/
def LewisWon43IsComplete {n : ℕ} (W R : Finset (LewisWon43Cell n)) : Prop :=
  R ⊆ W ∧
  ∀ c ∈ W,
    (∃! d : LewisWon43Cell n, d ∈ R ∧ LewisWon43SameAcross W c d) ∧
    (∃! d : LewisWon43Cell n, d ∈ R ∧ LewisWon43SameDown W c d)

/-- The numerator obtained by counting successful boards in the uniform sample space. -/
noncomputable def LewisWon43AdmittingCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (LewisWon43Cell n)).powerset.filter
    (fun W => ∃ R : Finset (LewisWon43Cell n), LewisWon43IsComplete W R)).card

noncomputable def LewisWon43AdmittingFraction (n : ℕ) : ℝ :=
  (LewisWon43AdmittingCount n : ℝ) / (2 : ℝ) ^ (n * n)

/-- Lewis–Won Question 4.3, asymptotic clause, for the uniform sample of all square grids. -/
def wishpool_target_prop : Prop :=
  ∃ c : ℝ,
    c = Real.log 2 -
      sSup {x : ℝ | ∃ k : ℕ, 0 < k ∧
        x = Real.log (LewisWon43AdmittingCount k : ℝ) / ((k : ℝ) + 1) ^ (2 : ℕ)} ∧
    (-Real.log (255 / 256 : ℝ)) / 12 ≤ c ∧
    c ≤ Real.log 2 / 2 ∧
    Filter.Tendsto
      (fun n : ℕ => (-Real.log (LewisWon43AdmittingFraction n)) / (n : ℝ) ^ (2 : ℕ))
      Filter.atTop (nhds c)
