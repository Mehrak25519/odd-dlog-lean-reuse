import Mathlib

-- Support extracted from ColumnOps.lean, OddRank.lean and OddSplit.lean.
set_option autoImplicit false
namespace ColumnOps
variable {L : ℕ} {I : Type*}
abbrev Vec (L : ℕ) (I : Type*) := I → ZMod L

def Sp : List (Vec L I) → Vec L I → Prop
  | [], x => x=0
  | v::vs,x => ∃ a : ZMod L, ∃ y, Sp vs y ∧ x = a • v + y

theorem zero_sp (vs : List (Vec L I)) : Sp vs 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact ⟨0,0,ih,by simp⟩

theorem mem_sp {vs : List (Vec L I)} {x : Vec L I} (h : x ∈ vs) : Sp vs x := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with h|h
    · exact ⟨1,0,zero_sp _,by simp [h]⟩
    · exact ⟨0,x,ih h,by simp⟩

theorem sp_add {vs : List (Vec L I)} {x y : Vec L I} (hx : Sp vs x)
    (hy : Sp vs y) : Sp vs (x+y) := by
  induction vs generalizing x y with
  | nil => change x=0 at hx; change y=0 at hy; simp [Sp,hx,hy]
  | cons v vs ih =>
    obtain ⟨a,x,hx,rfl⟩ := hx
    obtain ⟨b,y,hy,rfl⟩ := hy
    exact ⟨a+b,x+y,ih hx hy,by rw [add_smul,add_add_add_comm]⟩

theorem sp_scale {vs : List (Vec L I)} {x : Vec L I} (a : ZMod L) (hx : Sp vs x) :
    Sp vs (a • x) := by
  induction vs generalizing x with
  | nil => change x=0 at hx; simp [Sp,hx]
  | cons v vs ih =>
    obtain ⟨b,x,hx,rfl⟩ := hx
    exact ⟨a*b,a • x,ih hx,by rw [smul_add,smul_smul]⟩
end ColumnOps

namespace OddRank
open Finset
section Primitive
variable {A R : Type*} [Fintype A] [CommRing R]

def Primitive (v : A → R) : Prop := ∃ c : A → R, (∑ a, c a * v a) = 1

theorem minor_reconstruct (c v x : A → R) (hc : (∑ a, c a*v a) = 1)
    (h : ∀ a b, v a*x b = v b*x a) :
    (∑ a, c a*x a) • v = x := by
  funext b
  change (∑ a, c a*x a)*v b = x b
  calc
    _ = (∑ a, c a*v a)*x b := by
      rw [sum_mul, sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_assoc, mul_comm (x a), ← h a b, mul_assoc]
    _ = x b := by rw [hc, one_mul]
end Primitive
end OddRank

namespace OddSplit

/-- All prime powers over primes dividing b remain on the gcd side.
    The proof works with the upper bound 2^t ≥ n, including equality. -/
theorem split (n b t : ℕ) (hn : 0 < n) (ht : n ≤ 2^t) :
    let g := Nat.gcd n (b^t)
    g*(n/g) = n ∧ g.Coprime (n/g) ∧ b.Coprime (n/g) := by
  let g := Nat.gcd n (b^t)
  have hg : g*(n/g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : b.Coprime (n/g) := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpm
    have hmul : g*p ∣ n := hg ▸ Nat.mul_dvd_mul_left g hpm
    have inductionStep (i : ℕ) (hi : i ≤ t) : p^i ∣ g := by
      induction i with
      | zero => rw [pow_zero]; exact one_dvd _
      | succ i ih =>
        apply Nat.dvd_gcd
        · rw [pow_succ]
          exact dvd_trans (Nat.mul_dvd_mul (ih (by omega)) (dvd_refl p)) hmul
        · exact dvd_trans (pow_dvd_pow_of_dvd hpb _) (Nat.pow_dvd_pow b hi)
    have hlarge : p^(t+1) ∣ n := by
      rw [pow_succ]
      exact dvd_trans (Nat.mul_dvd_mul (inductionStep t le_rfl) (dvd_refl p)) hmul
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show t < t+1 by omega)))
      ((Nat.pow_le_pow_left hp.two_le (t+1)).trans ((Nat.le_of_dvd hn hlarge).trans ht))
  exact ⟨hg,(hb.pow_left t).of_dvd_left (Nat.gcd_dvd_right _ _),hb⟩

end OddSplit
