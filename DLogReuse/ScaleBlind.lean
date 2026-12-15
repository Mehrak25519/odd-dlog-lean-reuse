import Mathlib
/-! An interface for tables readable up to a common multiplier. -/
set_option autoImplicit false
namespace Samples
variable {Z J : Type*} [CommGroup J]

def ratios (base : Z → J) (z₀ : Z) (z : Z) := base z / base z₀

/-- Only these scaled families, not arbitrary inputs. -/
def Reads (base : Z → J) (N : ℕ) (read : (Z → J) → ℕ) : Prop :=
  ∀ x : ℕ, x < N → ∀ c : J, read (fun z => c * base z ^ x) = x

theorem normalize (base : Z → J) (z₀ : Z) (x : ℕ) (z : Z) :
    ratios base z₀ z ^ x = (base z₀ ^ x)⁻¹ * base z ^ x := by
  rw [ratios,div_pow,div_eq_mul_inv,mul_comm]

theorem generate [Finite J] {base : Z → J} {read : (Z → J) → ℕ}
    (z₀ : Z) (h : Reads base (Nat.card J) read) :
    Subgroup.closure (Set.range (ratios base z₀)) = ⊤ := by
  let H := Subgroup.closure (Set.range (ratios base z₀))
  apply H.eq_top_of_card_eq
  refine Nat.le_antisymm H.card_le_card_group (le_of_not_gt ?_)
  intro ht
  have e (z : Z) : (base z₀ ^ Nat.card H)⁻¹ * base z ^ Nat.card H = 1 := by
    rw [← normalize]
    let y : H := ⟨ratios base z₀ z,Subgroup.subset_closure (Set.mem_range_self z)⟩
    exact congrArg (fun u : H => u.val) (pow_card_eq_one' (x:=y))
  have zero : read (fun _ => 1) = 0 := by
    simpa only [pow_zero,mul_one] using h 0 Nat.card_pos 1
  have hh := h _ ht ((base z₀ ^ Nat.card H)⁻¹)
  simp only [e,zero] at hh
  exact Nat.card_pos.ne hh

end Samples
