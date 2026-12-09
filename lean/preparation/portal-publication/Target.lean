import Mathlib

/-- The nontrivial proper divisors of a permutation length. -/
def bouvelProperDivisor (n k : ℕ) : Prop :=
  1 < k ∧ k < n ∧ k ∣ n

/-- An upset of the nontrivial proper divisors, ordered by divisibility. -/
def bouvelProperDivisorUpset (n : ℕ) (U : Set ℕ) : Prop :=
  U ⊆ {k | bouvelProperDivisor n k} ∧
    ∀ ⦃k l⦄, k ∈ U → bouvelProperDivisor n l → k ∣ l → l ∈ U

/-- The fibers of a labeling partition the positions into increasing subsequences. -/
def bouvelIncreasingRoot {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  0 < k ∧ k ∣ n ∧ ∃ label : Fin n → Fin k,
    (∀ ⦃i j⦄, i < j → label i = label j → π i < π j) ∧
    ∀ c : Fin k, (Finset.univ.filter fun i => label i = c).card = n / k

/-- The nontrivial root counts of one permutation. -/
def bouvelRootProfile {n : ℕ} (π : Equiv.Perm (Fin n)) : Set ℕ :=
  {k | 1 < k ∧ k < n ∧ bouvelIncreasingRoot π k}

/-- The first failure of universality in Bouvel–Fertin–Vialette, §5.2. -/
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 0 < n → n < 30 → ∀ U : Set ℕ, bouvelProperDivisorUpset n U →
    ∃ π : Equiv.Perm (Fin n), bouvelRootProfile π = U) ∧
  ∃ U : Set ℕ, bouvelProperDivisorUpset 30 U ∧
    ∀ π : Equiv.Perm (Fin 30), bouvelRootProfile π ≠ U
