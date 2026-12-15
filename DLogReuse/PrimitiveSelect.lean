import DLogReuse.PrimitiveSupport
/-! Unfactored scan. Combine whole columns by CRT idempotents, not one
    invertible coordinate across L. The exponent is an explicit bit length. -/
set_option autoImplicit false
namespace SelectGen
open ColumnOps OddRank
variable {L : ℕ} {A : Type*}

def idempotent (g k : ℕ) :=
  if k=1 then 0 else if hc : g.Coprime k then (Nat.chineseRemainder hc 0 1).val else 0

theorem crt_id (g k : ℕ) (hc : g.Coprime k) :
    g ∣ idempotent g k ∧ idempotent g k ≡ 1 [MOD k] := by
  unfold idempotent
  by_cases he : k=1
  · rw [if_pos he,he]; exact ⟨dvd_zero _, Nat.modEq_one⟩
  · rw [if_neg he,dif_pos hc]
    exact ⟨Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder hc 0 1).property.1,
      (Nat.chineseRemainder hc 0 1).property.2⟩

def keep (m b : ℕ) := Nat.gcd m (b^(m.log2+1))

def scan (m : ℕ) : List (Vec L A × A) → Vec L A
  | [] => 0
  | (x,a)::xs =>
    if m=1 then 0 else
    let g := keep m (x a).val
    let j : ZMod L := idempotent g (m/g)
    let y := scan g xs
    j • x + (1-j) • y

def pairs (as : List A) (cs : List (Vec L A)) : List (Vec L A × A) :=
  cs.flatMap (fun x => as.map (fun a => (x,a)))

def extract (as : List A) (cs : List (Vec L A)) := scan L (pairs as cs)

theorem scan_span (cs : List (Vec L A)) (t : List (Vec L A × A))
    (h : ∀ u ∈ t, u.1 ∈ cs) (m : ℕ) : Sp cs (scan m t) := by
  induction t generalizing m with
  | nil => exact zero_sp _
  | cons u us ih =>
    obtain ⟨x,a⟩ := u
    rw [scan]
    split
    · exact zero_sp _
    · exact sp_add (sp_scale _ (mem_sp (h (x,a) (by simp))))
        (sp_scale _ (ih (fun u hu => h u (by simp [hu])) _))

theorem extract_span (as : List A) (cs : List (Vec L A)) :
    Sp cs (extract as cs) := by
  apply scan_span
  intro u hu
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact hx

def red {p : ℕ} (h : p ∣ L) : ZMod L →+* ZMod p := ZMod.castHom h _

theorem red_zero [NeZero L] {p : ℕ} (h : p ∣ L) (x : ZMod L) :
    red h x = 0 ↔ p ∣ x.val := by
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,← map_natCast (red h),ZMod.natCast_zmod_val]

/-- Every still relevant prime with a witness anywhere in the remaining
    list has some nonzero output coordinate modulo that prime. -/
theorem scan_hits [NeZero L] {p : ℕ} (hp : Nat.Prime p) (h : p ∣ L)
    (m : ℕ) (hm : 0 < m) (hd : p ∣ m) (t : List (Vec L A × A))
    (hits : ∃ u ∈ t, red h (u.1 u.2) ≠ 0) :
    ∃ a, red h (scan m t a) ≠ 0 := by
  induction t generalizing m with
  | nil => simp at hits
  | cons u us ih =>
    obtain ⟨x,a⟩ := u
    have he : m ≠ 1 := fun h1 => hp.not_dvd_one (h1 ▸ hd)
    let b := (x a).val
    let g := keep m b
    let k := m/g
    have hbit : m ≤ 2^(m.log2+1) :=
      Nat.le_of_lt ((Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _))
    have sp : g*k=m ∧ g.Coprime k ∧ b.Coprime k :=
      OddSplit.split m b _ hm hbit
    obtain ⟨hj,hj'⟩ := crt_id g k sp.2.1
    rw [scan,if_neg he]
    change ∃ a', red h ((((idempotent g k:ℕ):ZMod L) • x +
      (1-((idempotent g k:ℕ):ZMod L)) • scan g us) a') ≠ 0
    have ht : p ∣ g*k := sp.1.symm ▸ hd
    rcases hp.dvd_mul.mp ht with hg|hk
    · have hb : p ∣ b := hp.dvd_of_dvd_pow
        (dvd_trans hg (Nat.gcd_dvd_right m (b^(m.log2+1))))
      have hn : ∃ u ∈ us, red h (u.1 u.2) ≠ 0 := by
        obtain ⟨u,hu,ht'⟩ := hits
        rcases List.mem_cons.mp hu with rfl|hu
        · exact (ht' ((red_zero h _).mpr hb)).elim
        · exact ⟨u,hu,ht'⟩
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hm
      obtain ⟨i,hi⟩ := ih g hg0 hg hn
      have zr : (idempotent g k:ZMod p)=0 :=
        (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hg hj)
      exact ⟨i,by simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,
        map_natCast,map_sub,map_one,zr,zero_mul,sub_zero,one_mul,zero_add] using hi⟩
    · have hb : ¬p ∣ b := fun hf => hp.not_dvd_one
        (sp.2.2.gcd_eq_one ▸ Nat.dvd_gcd hf hk)
      have zr : (idempotent g k:ZMod p)=1 := by
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hj'.of_dvd hk)
      refine ⟨a,?_⟩
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_natCast,map_sub,
        map_one,zr,one_mul,sub_self,zero_mul,add_zero]
      exact (red_zero h _).not.mpr hb

theorem vanish {p : ℕ} (h : p ∣ L) (cs : List (Vec L A))
    (hz : ∀ v ∈ cs, ∀ a, red h (v a)=0) (x : Vec L A) (hx : Sp cs x) (a : A) :
    red h (x a)=0 := by
  induction cs generalizing x with
  | nil => change x=0 at hx; simp [hx]
  | cons v vs ih =>
    obtain ⟨r,y,hy,rfl⟩ := hx
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,hz v (by simp),
      ih (fun v hv => hz v (by simp [hv])) y hy,mul_zero,zero_add]

variable [Fintype A] [NeZero L]

theorem survives (as : List A) (ha : ∀ a, a∈as) (cs : List (Vec L A))
    (v : Vec L A) (hv : Sp cs v) (hpv : Primitive v)
    (p : ℕ) (hp : Nat.Prime p) (h : p ∣ L) :
    ∃ a, red h (extract as cs a) ≠ 0 := by
  apply scan_hits hp h L (NeZero.pos L) h
  by_contra! he
  have hz (x) (hx : x∈cs) (a : A) : red h (x a)=0 :=
    he (x,a) (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨a,ha a,rfl⟩⟩)
  obtain ⟨c,hc⟩ := hpv
  have ht := congrArg (red h) hc
  simp only [map_sum,map_mul,vanish h cs hz v hv,mul_zero,Finset.sum_const_zero,map_one] at ht
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  exact zero_ne_one ht

omit [Fintype A] [NeZero L] in
/-- A linear equivalence determines a common direction without specifying a basis. -/
theorem collinear (S : Submodule (ZMod L) (Vec L A)) (h : Nonempty (ZMod L ≃ₗ[ZMod L] S))
    (x v : Vec L A) (hx : x∈S) (hv : v∈S) (a b : A) : v a * x b = v b * x a := by
  obtain ⟨e⟩ := h
  obtain ⟨r,hr⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨s,hs⟩ := e.surjective ⟨v,hv⟩
  have h1 (t : ZMod L) (i : A) : (e t).val i=t*(e 1).val i := by
    have ht : e t=t • e 1 := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [ht];rfl
  change (⟨v,hv⟩:S).val a * (⟨x,hx⟩:S).val b =
    (⟨v,hv⟩:S).val b * (⟨x,hx⟩:S).val a
  rw [← hr,← hs,h1 s a,h1 r b,h1 s b,h1 r a]
  ring

theorem extract_ok (as : List A) (ha : ∀ a, a∈as) (cs : List (Vec L A))
    (S : Submodule (ZMod L) (Vec L A)) (hc : ∀ x, Sp cs x ↔ x∈S)
    (v : Vec L A) (hv : v∈S) (hpv : Primitive v)
    (he : Nonempty (ZMod L ≃ₗ[ZMod L] S)) :
    extract as cs ∈ S ∧ Primitive (extract as cs) := by
  let x := extract as cs
  have hx : x∈S := (hc _).mp (extract_span _ _)
  have hm := collinear S he x v hx hv
  have hits := survives as ha cs v ((hc _).mpr hv) hpv
  obtain ⟨c,hu⟩ := hpv
  let r := ∑ a, c a * x a
  have hr : r • v = x := minor_reconstruct c v x hu hm
  have hurd : r.val.Coprime L := by
    apply Nat.coprime_of_dvd
    intro p hp hpr h
    obtain ⟨i,hi⟩ := hits p hp h
    apply hi
    change red h (x i)=0
    rw [← hr,Pi.smul_apply,smul_eq_mul,map_mul,(red_zero h _).mpr hpr,zero_mul]
  have hur : IsUnit r := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr hurd
  obtain ⟨s,hs⟩ := hur.exists_right_inv
  refine ⟨hx,fun a => s*c a,?_⟩
  change ∑ a, s*c a*x a = 1
  simp only [mul_assoc,← Finset.mul_sum]
  exact (mul_comm s r).trans hs
end SelectGen
