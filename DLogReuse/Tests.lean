import DLogReuse

set_option autoImplicit false

namespace DLogReuseTests

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Add x₁=3, then try to zero the unused x₂ and (unsuccessfully) x₁.
def row (i : ℕ) : AffineRows.Row (ZMod 5) (Fin 3) :=
  AffineRows.coord (⟨i % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)

def affineTrial : Option (Fin 3 → ZMod 5) :=
  (AffineRows.solve ([0, 1, 2] : List (Fin 3))
      (AffineRows.zeroState (ZMod 5) (Fin 3)) [(row 1, 3)]).map
    (fun s => AffineRows.squeeze [0, 1, 2] row s 2)

#guard (affineTrial.map (fun x => (x 1, x 2)) == some (3, 0))

example {K I : Type*} [Field K] [Fintype I] [DecidableEq I] [DecidableEq K]
    (ids : List I) (hi : ∀ i, i ∈ ids) (a : ℕ → AffineRows.Row K I)
    (s : AffineRows.State K I) (P : AffineRows.V K I → Prop)
    (hs : AffineRows.Represents s P) (m : ℕ) :
    P (AffineRows.squeeze ids a s m) ∧
      ∀ y, P y → ∀ k, AffineRows.Below a m k y →
        AffineRows.Below a m k (AffineRows.squeeze ids a s m) :=
  AffineRows.squeeze_ok ids hi a s P hs m

example {Z J : Type*} [CommGroup J] [Finite J] {base : Z → J}
    {read : (Z → J) → ℕ} (z₀ : Z)
    (h : Samples.Reads base (Nat.card J) read) :
    Subgroup.closure (Set.range (Samples.ratios base z₀)) = ⊤ :=
  Samples.generate z₀ h

def c₁ : Fin 2 → ZMod 6 := ![2, 0]
def c₂ : Fin 2 → ZMod 6 := ![0, 3]

-- Neither column alone is primitive; the scan combines both.
#guard (let x := SelectGen.extract [0, 1] [c₁, c₂]; (x 0, x 1) == (2, 3))

example {L : ℕ} {A : Type*} [Fintype A] [NeZero L]
    (as : List A) (ha : ∀ a, a ∈ as) (cs : List (A → ZMod L))
    (S : Submodule (ZMod L) (A → ZMod L))
    (hc : ∀ x, ColumnOps.Sp cs x ↔ x ∈ S)
    (v : A → ZMod L) (hv : v ∈ S) (hpv : OddRank.Primitive v)
    (he : Nonempty (ZMod L ≃ₗ[ZMod L] S)) :
    SelectGen.extract as cs ∈ S ∧ OddRank.Primitive (SelectGen.extract as cs) :=
  SelectGen.extract_ok as ha cs S hc v hv hpv he

end DLogReuseTests

#print axioms AffineRows.squeeze_ok
#print axioms Samples.generate
#print axioms SelectGen.extract_ok
