import DLogReuse.AffineRows
/-! Descending degree constraints, continuing from the first elimination.
    On a contradiction the current witness already has minimum degree. -/
set_option autoImplicit false
namespace AffineRows
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq K] [DecidableEq I]

def solve (ids : List I) (s : State K I) : List (Row K I × K) → Option (State K I)
  | [] => some s
  | (f,b)::rs => match step ids s f b with
    | none => none
    | some t => solve ids t rs

def Fits (rs : List (Row K I × K)) (y : V K I) :=
  ∀ r ∈ rs, r.1 y = r.2

theorem solve_ok (ids : List I) (hi : ∀ i, i∈ids) (s : State K I)
    (P : V K I → Prop) (hs : Represents s P) (rs : List (Row K I × K)) :
    Exact (solve ids s rs) (fun y => P y ∧ Fits rs y) := by
  induction rs generalizing s P with
  | nil =>
    have he : (fun y => P y ∧ Fits [] y) = P := by funext; simp [Fits]
    rw [he];exact hs
  | cons r rs ih =>
    obtain ⟨f,b⟩ := r
    have he : (fun y => P y ∧ Fits ((f,b)::rs) y) =
        (fun y => (P y ∧ f y=b) ∧ Fits rs y) := by
      funext; simp [Fits,and_assoc]
    rw [he,solve]
    have ht := step_ok ids hi P s hs f b
    cases h : step ids s f b with
    | none =>
      rw [h] at ht
      exact fun y hy => ht y hy.1
    | some t =>
      rw [h] at ht
      exact ih _ _ ht

theorem start (ids : List I) (hi : ∀ i, i∈ids) (rs : List (Row K I × K)) :
    Exact (solve ids (zeroState K I) rs) (Fits rs) := by
  have h : Represents (zeroState K I) (fun _ => True) :=
    ⟨fun _ => trivial, fun y _ => zero_add _⟩
  simpa only [true_and] using solve_ok ids hi _ _ h rs

def Below (a : ℕ → Row K I) (m k : ℕ) (y : V K I) :=
  ∀ i, k < i → i ≤ m → a i y=0

def squeeze (ids : List I) (a : ℕ → Row K I) (s : State K I) : ℕ → V K I
  | 0 => s.x
  | m+1 =>
    match step ids s (a (m+1)) 0 with
    | none => s.x
    | some t => squeeze ids a t m

omit [Fintype I] [DecidableEq K] [DecidableEq I] in
theorem witness (P : V K I → Prop) (s : State K I) (hs : Represents s P) :
    P s.x := by simpa only [eval,map_zero,add_zero] using hs.1 0

theorem squeeze_ok (ids : List I) (hi : ∀ i, i∈ids) (a : ℕ → Row K I)
    (s : State K I) (P : V K I → Prop) (hs : Represents s P) (m : ℕ) :
    P (squeeze ids a s m) ∧ ∀ y, P y → ∀ k, Below a m k y → Below a m k (squeeze ids a s m) := by
  induction m generalizing s P with
  | zero =>
    refine ⟨witness P s hs,?_⟩
    intro y _ k _ i h h'
    omega
  | succ m ih =>
    have ht := step_ok ids hi P s hs (a (m+1)) 0
    rw [squeeze]
    cases h : step ids s (a (m+1)) 0 with
    | none =>
      rw [h] at ht
      refine ⟨witness P s hs,?_⟩
      intro y hy k hb i hk hi'
      exact (ht y ⟨hy,hb _ (by omega) le_rfl⟩).elim
    | some t =>
      rw [h] at ht
      obtain ⟨h0,h1⟩ := ih t (fun y => P y ∧ a (m+1) y=0) ht
      refine ⟨h0.1,?_⟩
      intro y hy k hb i hk hi'
      by_cases he : i=m+1
      · rw [he];exact h0.2
      exact h1 y ⟨hy,hb _ (by omega) le_rfl⟩ k (fun j hj hj' => hb j hj (by omega))
        i hk (by omega)
end AffineRows
