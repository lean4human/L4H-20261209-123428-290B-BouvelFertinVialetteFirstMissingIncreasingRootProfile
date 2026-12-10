-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification

open D5.S3.Combinatorics.Permutation.IncreasingRoots

private theorem bouvel_root_profile_eq {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    bouvelRootProfile π = RootProfile π := by
  ext k
  change (1 < k ∧ k < n ∧ bouvelIncreasingRoot π k) ↔
    (1 < k ∧ k < n ∧ IncreasingRoot π k)
  rw [ExactClassification.increasingRoot_iff_paper_fibers hn π] <;> rfl

private theorem bouvel_excluded_profile_upset : bouvelProperDivisorUpset 30 excludedProfile := by
  constructor
  · intro k hk
    change 1 < k ∧ k < 30 ∧ k ∣ 30
    simp only [excludedProfile, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro k l hk hl hkl
    change 1 < l ∧ l < 30 ∧ l ∣ 30 at hl
    obtain ⟨hlower, hupper, hdiv⟩ := hl
    simp only [excludedProfile, Set.mem_insert_iff, Set.mem_singleton_iff] at hk ⊢
    interval_cases l <;> norm_num at hdiv <;> norm_num
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num at hkl

theorem wishpool_solution : wishpool_target_prop := by
  classical
  constructor
  · intro n hn hsmall U hU
    have hUpstream : ExactClassification.ProperDivisorUpset n U := hU
    have hRealized : ∃ π : Equiv.Perm (Fin n), RootProfile π = U := by
      by_contra hMissing
      exact ExactClassification.result (Or.inl ⟨n, hn, hsmall, U, hUpstream, hMissing⟩)
    obtain ⟨π, hπ⟩ := hRealized
    exact ⟨π, (bouvel_root_profile_eq hn π).trans hπ⟩
  · refine ⟨excludedProfile, bouvel_excluded_profile_upset, ?_⟩
    intro π hπ
    have hRealized : ∃ q : Equiv.Perm (Fin 30), RootProfile q = excludedProfile :=
      ⟨π, (bouvel_root_profile_eq (by decide) π).symm.trans hπ⟩
    exact ExactClassification.result (Or.inr (Or.inl ⟨excludedProfile, fun hCriterion =>
      (hCriterion.mp hRealized).2 rfl⟩))
