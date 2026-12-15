import Mathlib
/-! A consistent affine system is represented by a retraction onto its solutions.
    Eliminating a row uses a nonzero direction among the images of the ordinary
    basis. No oracle returns solutions or minimum degrees. -/
set_option autoImplicit false
namespace AffineRows
open Finset
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] [DecidableEq K]
abbrev V (K I : Type*) := I → K
abbrev Row (K I : Type*) [Field K] := V K I →ₗ[K] K
structure State (K I : Type*) [Field K] where
  x : V K I
  p : V K I →ₗ[K] V K I

def eval (s : State K I) (y : V K I) := s.x + s.p y

def Represents (s : State K I) (P : V K I → Prop) :=
  (∀ y, P (eval s y)) ∧ ∀ y, P y → eval s y = y

def zeroState (K I : Type*) [Field K] : State K I := ⟨0,LinearMap.id⟩
def basis (i : I) : V K I := fun j => if i=j then 1 else 0

def coord (i : I) : Row K I where
  toFun := fun x => x i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def pick (f : Row K I) (s : State K I) : List I → Option (V K I)
  | [] => none
  | i::is' =>
    let z := s.p (basis i)
    if f z = 0 then pick f s is' else some z

omit [Fintype I] in
theorem pick_some (f : Row K I) (s : State K I) (is' : List I) (z : V K I)
    (h : pick f s is' = some z) : f z ≠ 0 ∧ ∃ u, z = s.p u := by
  induction is' with
  | nil => contradiction
  | cons i is' ih =>
    simp only [pick] at h
    split at h
    · exact ih h
    next hn =>
      cases h
      exact ⟨hn,_,rfl⟩

omit [Fintype I] in
theorem pick_none (f : Row K I) (s : State K I) (is' : List I)
    (h : pick f s is' = none) : ∀ i ∈ is', f (s.p (basis i)) = 0 := by
  induction is' with
  | nil => simp
  | cons i is' ih =>
    simp only [pick] at h
    split at h
    · next he =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact he
      exact ih h _ hj
    · contradiction

theorem annihilate (f : Row K I) (s : State K I) (is' : List I) (hi : ∀ i, i∈is')
    (h : pick f s is' = none) (y : V K I) : f (s.p y) = 0 := by
  have dec : (∑ i, y i • (basis i : V K I)) = y := by
    funext j
    change (coord j : Row K I) (∑ i, y i • (basis i : V K I)) = y j
    rw [map_sum]
    simp [coord,basis,mul_ite]
  have hz (i) := pick_none f s is' h i (hi i)
  conv_lhs => rw [← dec]
  simp only [map_sum,map_smul,hz,smul_zero,sum_const_zero]

def project (f : Row K I) (b : K) (s : State K I) (z : V K I) : State K I where
  x := s.x - ((f s.x-b)/f z) • z
  p := {
    toFun := fun y => let v := s.p y; v - (f v / f z) • z
    map_add' := by
      intro a c
      simp only [map_add,add_div,add_smul]
      exact add_sub_add_comm _ _ _ _
    map_smul' := by
      intro a v
      simp only [map_smul,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul,mul_div_assoc] }

omit [Fintype I] [DecidableEq K] [DecidableEq I] in
theorem project_ok (P : V K I → Prop) (s : State K I) (hs : Represents s P)
    (f : Row K I) (b : K) (z : V K I) (hz : f z ≠ 0) (hu : ∃ u, z=s.p u) :
    Represents (project f b s z) (fun y => P y ∧ f y=b) := by
  have e (y) : eval (project f b s z) y =
      eval s y - ((f (eval s y)-b)/f z) • z := by
    simp only [eval,project,LinearMap.coe_mk,AddHom.coe_mk,map_add,
      show ∀ a c : K, a+c-b=a-b+c by intros;ring,add_div,add_smul]
    exact (add_sub_add_comm _ _ _ _).symm
  constructor
  · intro y
    rw [e]
    constructor
    · obtain ⟨u,rfl⟩ := hu
      simpa only [eval,map_sub,map_smul,add_sub_assoc] using
        hs.1 (y-((f (eval s y)-b)/f (s.p u)) • u)
    · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hz,sub_sub_cancel]
  · rintro y ⟨hy,hf⟩
    rw [e,hs.2 _ hy,hf,sub_self,zero_div,zero_smul,sub_zero]

/-- Materialize images of the ordinary basis. Storing a composite map as
    closures alone can repeatedly evaluate the preceding transformation. -/
def fetch {B : Type*} [Zero B] (i : I) : List (I × B) → B
  | [] => 0
  | (j,y)::ys => if i=j then y else fetch i ys

omit [Fintype I] in
theorem fetch_eq {B : Type*} [Zero B] (f : I → B) (is' : List I) (i : I) (h : i∈is') :
    fetch i (is'.map (fun j => (j,f j)))=f i := by
  induction is' with
  | nil => contradiction
  | cons j js ih =>
    simp only [List.map_cons,fetch]
    split
    · next e => rw [e]
    · next e => exact ih ((List.mem_cons.mp h).resolve_left e)

def columns (b : I → V K I) : V K I →ₗ[K] V K I where
  toFun y := ∑ i, y i • b i
  map_add' := by intros; simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    generalize (univ : Finset I)=t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t h ih => rw [sum_insert h,sum_insert h,smul_add,smul_smul,ih]

local instance listZero {B : Type*} : Zero (List B) := ⟨[]⟩

@[noinline] def store (is' : List I) (s : State K I) : State K I :=
  let xs := is'.map (fun i => (i,s.x i))
  let cs := is'.map (fun j =>
      let v := s.p (basis j)
      (j,is'.map (fun i => (i,v i))))
  ⟨fun i => fetch i xs,columns (fun j i => fetch i (fetch j cs))⟩

omit [DecidableEq K] in
theorem store_eq (is' : List I) (hi : ∀ i, i∈is') (s : State K I) : store is' s = s := by
  have eq : ∀ b : I → K, (fun i => fetch i (is'.map (fun j => (j,b j))))=b :=
    fun b => funext (fun i => fetch_eq b _ i (hi i))
  have e : (fun j i => fetch i (fetch j (is'.map (fun a =>
      (a,is'.map (fun r => (r,s.p (basis a) r))))))) = (fun j => s.p (basis j)) := by
    funext j
    rw [fetch_eq (fun a => is'.map (fun r => (r,s.p (basis a) r))) _ j (hi j)]
    exact eq _
  have p : columns (fun j => s.p (basis j)) = s.p := by
    apply LinearMap.ext
    intro v
    change (∑ i, v i • s.p (basis i)) = s.p v
    have dec : (∑ i, v i • (basis i : V K I)) = v := by
      funext j
      change (coord j : Row K I) (∑ i, v i • (basis i : V K I)) = v j
      rw [map_sum]
      simp [coord,basis,mul_ite]
    conv_rhs => rw [← dec,map_sum]
    simp only [map_smul]
  simp only [store,eq,e,p]

def step (is' : List I) (s : State K I) (f : Row K I) (b : K) : Option (State K I) :=
  match pick f s is' with
  | none => if f s.x=b then some s else none
  | some z => some (store is' (project f b s z))

def Exact (t : Option (State K I)) (P : V K I → Prop) : Prop :=
  match t with
  | none => ∀ y, ¬ P y
  | some s => Represents s P

theorem step_ok (is' : List I) (hi : ∀ i, i ∈ is') (P : V K I → Prop)
    (s : State K I) (hs : Represents s P) (f : Row K I) (b : K) :
    Exact (step is' s f b) (fun y => P y ∧ f y=b) := by
  unfold step
  cases hp : pick f s is' with
  | some z =>
    simp only [store_eq is' hi]
    exact project_ok _ s hs f b z (pick_some _ _ _ _ hp).1 (pick_some _ _ _ _ hp).2
  | none =>
    have he (y) : f (eval s y) = f s.x := by
      rw [eval,map_add,annihilate f s is' hi hp,add_zero]
    by_cases h : f s.x = b
    · simp only [if_pos h,Exact]
      exact ⟨fun y => ⟨hs.1 _,(he _).trans h⟩,fun y hy => hs.2 _ hy.1⟩
    · simp only [if_neg h,Exact]
      rintro y ⟨hy,hf⟩
      exact h ((he y).symm.trans ((congrArg f (hs.2 _ hy)).trans hf))
end AffineRows
