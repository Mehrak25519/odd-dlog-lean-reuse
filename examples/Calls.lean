import Assembly
import Samples
import Reader
import MinSolve

-- The generic call is about unique readout of scaled tables, not about
-- constructing such a readout or proving its cost.
example {Z J : Type*} [CommGroup J] [Finite J] {base : Z → J}
    {read : (Z → J) → ℕ} (z₀ : Z)
    (h : Samples.Reads base (Nat.card J) read) :
    Subgroup.closure (Set.range (Samples.ratios base z₀)) = ⊤ :=
  Samples.generate z₀ h

-- 8x ≡ 4 mod 12: period 3, least solution 2.
example : (Assembly.linear 12 8 4).period = 3 ∧
    (Assembly.linear 12 8 4).value = some 2 := by
  have hp : (Assembly.linear 12 8 4).period = 3 := by decide
  have h : Nat.ModEq 12 (8 * 2) 4 := by decide
  have w := ((Assembly.linear_spec (N := 12) (by decide) 8 4).all 2).mp h
  rw [hp] at w
  exact ⟨hp, w⟩

-- No solution for target 6, but the period does not disappear.
example : (Assembly.linear 12 8 6).period = 3 ∧
    (Assembly.linear 12 8 6).value = none := by decide

-- Period-one degenerate path.
example : (Assembly.linear 1 4 7).value = some 0 := by decide

#check AffineRows.squeeze_ok
#check Interpolation.pass_ok
#check Decoder.next_table
#check Decoder.reads
#check Assembly.merge_spec
#check Assembly.output
