-- trureturing-ref: cbad77744dcc7feafb27509da650c506834cdb96
import Target
import Perimeter

open Perim Finset

theorem wishpool_solution : wishpool_target_prop := by
  classical
  apply Perim.result.congr
  intro n
  congr 1
  let F (m : ℕ) := ∑ p : m.Partition,
    if (if m = 0 then 1 else peak p.parts + p.parts.card - 1) = n then wt p.parts else 0
  change W n = ∑ m ∈ range (n*n+1), F m
  rw [W, good, sum_filter, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold F
  apply sum_congr rfl
  intro p _
  simp only [ok]
