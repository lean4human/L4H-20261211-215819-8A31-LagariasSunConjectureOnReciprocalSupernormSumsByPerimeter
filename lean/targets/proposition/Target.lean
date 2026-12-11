import Mathlib

def wishpool_target_prop : Prop :=
  let partPrime (k : ℕ) : ℕ :=
    if k = 0 then 1 else Nat.nth Nat.Prime (k - 1)
  let perimeterWeight (n : ℕ) : ℝ :=
    (Finset.range (n * n + 1)).sum fun m =>
      Finset.univ.sum fun p : m.Partition =>
        let perimeter :=
          if m = 0 then 1 else p.parts.toFinset.sup id + p.parts.card - 1
        if perimeter = n then
          let supernorm := (p.parts.map partPrime).prod
          1 / (supernorm : ℝ)
        else 0
  Filter.Tendsto (fun n : ℕ => (n : ℝ) * perimeterWeight n)
    Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant))
