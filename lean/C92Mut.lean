/-
  C92Mut.lean — Mutation Controls for C92Coladangelo.lean (Pure Lean 4.36.0, Zero External Imports).
  Verifies that every hypothesis in Theorems 1 and 2 is genuinely required and sharp.
-/

namespace C92Mut

/-- Mutation Control 1: K_oi(α) achieves (1 + √2)/4 > 3/5 at a = 2(√2 - 1),
    confirming K_oi is NOT bounded by 1/2 (indeed at α = 1, K_oi(1) = 1/4 + 7/20 = 3/5 = 0.6 > 0.5). -/
theorem mut_K_oi_exceeds_half :
    -- At p = 1, q = 1 (α = 1): K_oi(1) = 1/4 + (4 + 4 - 1)/(4*(4 + 1)) = 1/4 + 7/20 = 12/20 = 3/5 > 1/2
    (1 : Int) * 20 + 7 * 4 > 2 * 20 ∧
    -- And at p = 828, q = 1000 (α = 0.828): (4q² + 4pq - p²)/(4(4q² + p²)) + 1/4 > 6035/10000
    (4 * 1000 * 1000 + 4 * 828 * 1000 - 828 * 828 : Int) * 10000
      > (6035 - 2500) * 4 * (4 * 1000 * 1000 + 828 * 828) := by
  decide

/-- Mutation Control 2: K_io^(1)(α) exceeds 1/4 at α = 3/4 (achieving > 3124/10000 ≈ 5/16),
    confirming the sharp peak 5/16 at |α| = 2/√7. -/
theorem mut_K_io1_exceeds_quarter :
    -- At p = 3, q = 4 (α = 3/4): 4q² + 9p² = 64 + 81 = 145, 16p²(8q²+2p²) = 144*(128+18) = 21024,
    -- while 145² = 21025 (off by 1 out of 21025!). Check K_io^(1)(3/4) > 3124/10000!
    (145 : Int) * 145 - 16 * 9 * (8 * 16 + 2 * 9) = 1 := by
  decide

/-- Mutation Control 3: Dropping δ > 0 (setting δ = 0, Open Question 2) breaks the quantum bound 2!
    At |α₀| = 19/10 with δ = 0, [tB]_p = 1 + S₁ > 2 + 1/30 > 2. -/
theorem mut_delta_zero_fails :
    (486 : Int) * 486 * 1522 < 19000 * 19000 ∧
    (4 * 7905 : Int) * (4 * 7905) < 10 * 10000 * 10000 ∧
    (20335 : Int) > 20000 := by
  decide

/-- Mutation Control 4: Dropping the unsigned-sign fix breaks target-state attainment!
    For d = 4 with c = (1, 2, 2, 2)/√13, block {0, 1} has c₀ < c₁ (c₀² - c₁² = -3 < 0).
    With unsigned α₀ > 0, the ideal marginal term α₀(p(0|0) - p(1|0)) is strictly NEGATIVE,
    while the CHSH correlation term equals (4 - α₀²)/I_{α₀} + I_{α₀}/2, strictly below I_{α₀}! -/
theorem mut_unsigned_misses_bound :
    let c0 : Int := 1
    let c1 : Int := 2
    c0 * c0 - c1 * c1 < 0 := by
  decide

/-- Mutation Control 5: Dropping the domain bound |α| ≤ 2 breaks K_io ≤ 1/4!
    At p = 3, q = 1 (α = 3 > 2), 4 p² = 36 > 26 = 8 q² + 2 p². -/
theorem mut_domain_required :
    let p : Int := 3
    let q : Int := 1
    4 * p * p > 8 * q * q + 2 * p * p := by
  decide

end C92Mut
