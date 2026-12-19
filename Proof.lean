/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Han Wu.

The voting model is adapted from Formal Conjectures. See NOTICE.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Choose
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! # Independent rankings, grid constructions and transitive sets -/

@[expose] public section

namespace Arxiv.«2603.04174»

/-- In the `k`-majority tournament of the $2k - 1$ linear orders $\sigma_i$, vertex `u` beats vertex
`v` if `u` precedes `v` in at least `k` of the orders. The `i`-th order puts `u` before `v` when
$\sigma_i(u) < \sigma_i(v)$. -/
def Beats {n k : ℕ} (σ : Fin (2 * k - 1) → Equiv.Perm (Fin n)) (u v : Fin n) : Prop :=
  k ≤ (Finset.univ.filter fun i => σ i u < σ i v).card

/-- A set of vertices is transitive if the relation `Beats` is transitive on it. In a tournament
this means that the induced subtournament is transitive. -/
def IsTransitiveSet {n k : ℕ} (σ : Fin (2 * k - 1) → Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, Beats σ u v → Beats σ v w → Beats σ u w

/-- The size $X$ of the largest transitive set of vertices. -/
noncomputable def maxTransitiveSize {n k : ℕ} (σ : Fin (2 * k - 1) → Equiv.Perm (Fin n)) : ℕ :=
  sSup {m | ∃ S : Finset (Fin n), IsTransitiveSet σ S ∧ S.card = m}

/-- The expectation $E[X(n, k)]$ when the $2k - 1$ orders are chosen uniformly and independently. -/
noncomputable def expectedMaxTransitiveSize (n k : ℕ) : ℝ :=
  (∑ σ : Fin (2 * k - 1) → Equiv.Perm (Fin n), (maxTransitiveSize σ : ℝ)) /
    (Fintype.card (Fin (2 * k - 1) → Equiv.Perm (Fin n)) : ℝ)

/-- The growth exponent $r_k$: the infimum of the $\alpha$ with $E[X(n, k)] \le n^\alpha$ for all
large `n`. -/
noncomputable def growthExponent (k : ℕ) : ℝ :=
  sInf {α : ℝ | ∃ N : ℕ, ∀ n ≥ N, expectedMaxTransitiveSize n k ≤ (n : ℝ) ^ α}

end Arxiv.«2603.04174»

/- ## Strict majority in a finite grid -/

open Finset
set_option maxHeartbeats 1200000
namespace MajorityProof

variable {m q : ℕ}

/- Swapping the two output labels at x leaves the value at y unchanged. -/
private def adjust (x y : Fin m) (b : Fin q) (f : Fin m → Fin q) (i : Fin m) : Fin q :=
  if i = x then Equiv.swap (f y) b (f i) else f i

private theorem adjust_inv {x y : Fin m} (h : x ≠ y) (b : Fin q) :
    Function.Involutive (adjust x y b) := by
  intro f
  funext i
  by_cases e : i = x <;> simp [adjust, e, h.symm]

theorem equal_count {x y : Fin m} (h : x ≠ y) :
    q * (∑ f : Fin m → Fin q, if f x = f y then 1 else 0) =
    Fintype.card (Fin m → Fin q) := by
  have key (b : Fin q) :
      (∑ f : Fin m → Fin q, if f x = f y then 1 else 0) =
      ∑ f : Fin m → Fin q, if f x = b then 1 else 0 := by
    apply Fintype.sum_equiv (show Equiv.Perm (Fin m → Fin q) from
      ⟨_, _, adjust_inv h b, adjust_inv h b⟩)
    intro f
    change _ = if adjust x y b f x = b then 1 else 0
    have hf : adjust x y b f x = b ↔ f x = f y := by
      simp only [adjust, ite_true]
      exact (Equiv.swap (f y) b).eq_symm_apply.symm.trans (by simp)
    simp [hf]
  calc
    _ = ∑ _b : Fin q, ∑ f : Fin m → Fin q, if f x = f y then 1 else 0 := by simp
    _ = ∑ b : Fin q, ∑ f : Fin m → Fin q, if f x = b then 1 else 0 :=
      sum_congr rfl fun b _ => key b
    _ = _ := by rw [sum_comm]; simp

theorem hash_count {x y : Fin m} (h : x ≠ y) :
    (q - 1) * Fintype.card (Fin m → Fin q) ≤
    2 * q * (∑ f : Fin m → Fin q, if f x < f y then 1 else 0) := by
  have sym :
      (∑ f : Fin m → Fin q, if f x < f y then 1 else 0) =
      ∑ f : Fin m → Fin q, if f y < f x then 1 else 0 := by
    apply Fintype.sum_equiv ((Equiv.swap x y).arrowCongr (Equiv.refl (Fin q)))
    intro f
    simp
  have tot :
      (∑ f : Fin m → Fin q, if f x < f y then 1 else 0) +
      (∑ f : Fin m → Fin q, if f y < f x then 1 else 0) +
      (∑ f : Fin m → Fin q, if f x = f y then 1 else 0) =
        Fintype.card (Fin m → Fin q) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _f : Fin m → Fin q, 1 := by
        apply sum_congr rfl
        intro f _
        split_ifs <;> omega
      _ = _ := by simp
  rw [← sym] at tot
  have z := congrArg (fun a : ℕ => q * a) tot

  rw [mul_add, equal_count h, mul_add] at z
  rw [Nat.sub_mul, one_mul, Nat.sub_le_iff_le_add]
  linarith only [z]

/-- We require strict increase in over half the coordinates for every ordered pair. -/
def Grid (m d B : ℕ) : Prop :=
  ∃ x : Fin m → Fin d → ℕ, (∀ i v, x i v < B) ∧
    ∀ i j, i < j → d < 2 * (univ.filter fun v => x i v < x j v).card

variable {L : ℕ}

private def pref (h : ℕ) (i : Fin m) : Fin m :=
  ⟨i.val / 2^h / 2, lt_of_le_of_lt
    (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) i.isLt⟩

private def bitAt (h : ℕ) (i : Fin m) := i.val / 2^h % 2

private lemma top_bit (i j : Fin (2^L)) (hij : i < j) :
    ∃ h : Fin L, pref h.val i = pref h.val j ∧ bitAt h.val i < bitAt h.val j := by
  let P := fun a : ℕ => i.val / 2^a ≠ j.val / 2^a
  have h0 : P 0 := by simpa [P] using (show i.val ≠ j.val by omega)
  have hL : ¬ P L := by simp [P, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt]
  let h := Nat.findGreatest P L
  have hp : P h := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hl : h < L := lt_of_le_of_ne (Nat.findGreatest_le L) (by intro e; exact hL (e ▸ hp))
  have he : ¬ P (h+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self h) hl
  simp only [P, pow_succ, ← Nat.div_div_eq_div_mul, ne_eq, not_not] at he
  refine ⟨⟨h,hl⟩, Fin.ext he, ?_⟩
  change i.val / 2^h % 2 < j.val / 2^h % 2
  have ho := Nat.div_le_div_right (c := 2^h) (show i.val ≤ j.val by omega)
  unfold P at hp
  omega

/- Compare the higher prefix, then its next bit, then the full input.
   At the highest differing bit the first comparison ties and the next is decisive. -/
private def digit (h : Fin L) (i : Fin (2^L)) (f : Fin (2^L) → Fin L) :=
  (2 * (f (pref h.val i)).val + bitAt h.val i) * L + (f i).val

private lemma place {a b x y : ℕ} (hab : a < b) (hx : x < L) :
    a * L + x < b * L + y := by
  have z := Nat.mul_le_mul_right L hab
  rw [Nat.succ_mul] at z
  omega

private lemma digit_lt (h : Fin L) (i : Fin (2^L)) (f : Fin (2^L) → Fin L) :
    digit h i f < 2 * L^2 := by
  have b : bitAt h.val i < 2 := Nat.mod_lt _ (by decide)
  have z : 2 * (f (pref h.val i)).val + bitAt h.val i < 2 * L := by omega
  simpa [digit, pow_two, mul_assoc] using place (y:=0) z (f i).isLt

private lemma best {i j : Fin (2^L)} {h : Fin L}
    (he : pref h.val i = pref h.val j) (hb : bitAt h.val i < bitAt h.val j)
    (f : Fin (2^L) → Fin L) : digit h i f < digit h j f := by
  apply place _ (f i).isLt
  rw [he]
  omega

abbrev Hash (L : ℕ) := Fin (2^L) → Fin L

private lemma other (i j : Fin (2^L)) (hij : i < j) (h : Fin L) :
    (L-1) * Fintype.card (Hash L) ≤ 2 * L *
    (∑ f : Hash L, if digit h i f < digit h j f then 1 else 0) := by
  by_cases he : pref h.val i = pref h.val j
  · refine le_trans (hash_count (q:=L) hij.ne) (Nat.mul_le_mul_left _ (sum_le_sum ?_))
    intro f _
    have po := congrArg Fin.val he
    change i.val / 2^h.val / 2 = j.val / 2^h.val / 2 at po
    have ho := Nat.div_le_div_right (c := 2^h.val) (show i.val ≤ j.val by omega)
    have hb : bitAt h.val i ≤ bitAt h.val j := by unfold bitAt; omega
    have hi (a : f i < f j) : digit h i f < digit h j f := by
      unfold digit
      rw [he]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_left hb _)) a
    split_ifs <;> omega
  · refine le_trans (hash_count (q:=L) he) (Nat.mul_le_mul_left _ (sum_le_sum ?_))
    intro f _
    have hi (a : f (pref h.val i) < f (pref h.val j)) : digit h i f < digit h j f := by
      apply place _ (f i).isLt
      have b : bitAt h.val i < 2 := Nat.mod_lt _ (by decide)
      omega
    split_ifs <;> omega

abbrev Index (L : ℕ) := Fin L × Hash L

private lemma many (hL : 2 ≤ L) (i j : Fin (2^L)) (hij : i < j) :
    Fintype.card (Index L) < 2 *
    ∑ a : Index L, if digit a.1 i a.2 < digit a.1 j a.2 then 1 else 0 := by
  obtain ⟨u, he, hb⟩ := top_bit i j hij
  let w := fun h : Fin L => ∑ f : Hash L, if digit h i f < digit h j f then 1 else 0
  let N := Fintype.card (Hash L)
  have hu : w u = N := by
    unfold w N
    simp [best he hb]
  have hpos : 0 < N := by
    let _ : NeZero L := ⟨by omega⟩
    exact Fintype.card_pos
  have main (h : Fin L) :
      (L-1) * N + (if h = u then (L+1) * N else 0) ≤ 2 * L * w h := by
    by_cases e : h = u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true e),e,hu, ← Nat.add_mul, show L - 1 + (L+1) = 2*L by omega]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e), add_zero]
      exact other i j hij h
  have step := sum_le_sum (s:=univ) (fun h _ => main h)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    sum_ite_eq', ite_eq_left_of_eq_true _ _ (eq_true (mem_univ _)), ← mul_sum] at step
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin]
  change L * N < 2 * ∑ h, w h
  have eq : L*((L-1)*N)+(L+1)*N = L*(L*N)+N := by
    rw [← mul_assoc, ← add_mul, Nat.mul_sub, mul_one,
      show L*L - L + (L+1) = L*L+1 by have : L ≤ L*L := Nat.le_mul_of_pos_right L (by omega); omega, add_mul, one_mul, mul_assoc]
  rw [eq] at step
  by_contra! z
  have z' := Nat.mul_le_mul_left L z
  linarith only [z', hpos, step]

/- Duplicate the comparison coordinates and add a constant one to make the count odd. -/
theorem grid_exists (hL : 2 ≤ L) :
    ∃ k : ℕ, 1 ≤ k ∧ Grid (2^L) (2*k-1) (2*L^2) := by
  let D := Fintype.card (Index L)
  let A := Option (Bool × Index L)
  have ha : Fintype.card (Fin (2*(D+1)-1)) = Fintype.card A := by
    simp only [A, Fintype.card_option, Fintype.card_prod Bool, Fintype.card_bool,
      Fintype.card_fin, D]
    omega
  let e := Fintype.equivOfCardEq ha
  let X : Fin (2^L) → A → ℕ := fun i a => match a with
    | none => 0
    | some (_,h,f) => digit h i f
  refine ⟨D+1, by omega, fun i v => X i (e v), ?_, ?_⟩
  · intro i v
    dsimp
    cases e v with
    | none => change 0 < 2*L^2; exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    | some a => exact digit_lt _ _ _
  · intro i j hij
    rw [card_filter]
    let g := fun a : A => if X i a < X j a then 1 else 0
    change _ < 2 * ∑ v, g (e v)
    rw [Equiv.sum_comp e g, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
    have hh := many hL i j hij
    simp only [g,X,lt_self_iff_false,ite_false,zero_add]
    unfold D
    omega

end MajorityProof


/- ## Lexicographic powers and choice of scale -/

open Finset
namespace MajorityProof

variable {m d B : ℕ}

/- Repeat the alphabet in lexicographic order, keeping the voter count fixed. -/
theorem grid_pow (g : Grid m d B) (hm : 0 < m) (t : ℕ) :
    Grid (m^t) d (B^t) := by
  obtain ⟨x,hx,hord⟩ := g
  induction t with
  | zero =>
    refine ⟨fun _ _ => 0, by simp, ?_⟩
    intro i j h
    have z := j.isLt
    have he : m^0 = 1 := pow_zero _
    omega
  | succ t ih =>
    obtain ⟨y,hy,ho⟩ := ih
    rw [pow_succ',pow_succ']
    have hp : 0 < m^t := Nat.pow_pos hm
    let a := fun i : Fin (m*m^t) =>
      (⟨i.val / m^t, (Nat.div_lt_iff_lt_mul hp).mpr i.isLt⟩ : Fin m)
    let b := fun i : Fin (m*m^t) =>
      (⟨i.val % m^t, Nat.mod_lt _ hp⟩ : Fin (m^t))
    have first (i j : Fin (m*m^t)) (v : Fin d) (h : x (a i) v < x (a j) v) :
        x (a i) v * B^t + y (b i) v < x (a j) v * B^t + y (b j) v := by
      have z := Nat.mul_le_mul_right (B^t) h
      rw [Nat.succ_mul] at z
      have hh := hy (b i) v
      omega
    refine ⟨fun i v => x (a i) v * B^t + y (b i) v, ?_, ?_⟩
    · intro i v
      dsimp only
      have z := Nat.mul_le_mul_right (B^t) (hx (a i) v)
      rw [Nat.succ_mul] at z
      have hh := hy (b i) v
      omega
    · intro i j h
      have le : a i ≤ a j := Nat.div_le_div_right (show i.val ≤ j.val by omega)
      rcases le.eq_or_lt with e|e
      · have hb : b i < b j := by
          have he : i.val / m^t = j.val / m^t := congrArg Fin.val e
          have z := Nat.mod_add_div i.val (m^t)
          rw [he] at z
          have z' := Nat.mod_add_div j.val (m^t)
          change i.val % m^t < j.val % m^t
          omega
        apply lt_of_lt_of_le (ho _ _ hb)
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro v hv
        exact mem_filter.mpr ⟨mem_univ _, by dsimp only; rw [e]; exact Nat.add_lt_add_left (mem_filter.mp hv).2 _⟩
      · apply lt_of_lt_of_le (hord _ _ e)
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro v hv
        exact mem_filter.mpr ⟨mem_univ _, first i j v (mem_filter.mp hv).2⟩

private theorem sq (u : ℕ) (hu : 4 ≤ u) : u*u ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem large_grid (R : ℕ) :
    ∃ k m B : ℕ, 1 ≤ k ∧ 2 ≤ B ∧ 2 * B^(2*R) < m ∧ Grid m (2*k-1) B := by
  let u := 6*R+4
  let L := 2^u
  have hu : 4 ≤ u := by unfold u; omega
  have lt : 1+(1+u*2)*(2*R) < L := by
    apply lt_of_lt_of_le _ (sq u hu)
    unfold u
    nlinarith
  have hl : 2 ≤ L := by omega
  obtain ⟨k,hk,g⟩ := grid_exists hl
  refine ⟨k,2^L,2*L^2,hk,by nlinarith,?_,g⟩
  have hw : 2 * (2 * L^2)^(2*R) = 2^(1+(1+u*2)*(2*R)) := by
    conv => rhs; rw [pow_add,pow_one,pow_mul,pow_add,pow_one,pow_mul _ u 2]
  rw [hw]
  exact pow_lt_pow_right₀ (by decide) lt

end MajorityProof


/- ## Uniform rankings and counts of occupied cells -/

open Finset
namespace MajorityProof

variable {n d s m : ℕ}
lemma ordered (u : Fin n → ℕ) :
    ∃ p : Equiv.Perm (Fin n), ∀ i j, u i < u j → p i < p j := by
  let K := fun i => u i * n + i.val
  have inc {i j : Fin n} (h : u i < u j) : K i < K j := by
    have z := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at z
    unfold K
    omega
  let S := fun i => univ.filter fun j => K j < K i
  have nt (i : Fin n) : i ∉ S i := by simp [S]
  have lt (i : Fin n) : (S i).card < n := by
    have sub : S i ⊂ univ := ⟨subset_univ _, fun e => nt i (e (mem_univ _))⟩
    simpa using card_lt_card sub
  let r := fun i => (⟨(S i).card,lt i⟩ : Fin n)
  have mono {i j} (h : K i < K j) : r i < r j := by
    change (S i).card < (S j).card
    apply card_lt_card
    refine ⟨?_, fun e => nt i (e (mem_filter.mpr ⟨mem_univ _, h⟩))⟩
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp ha).2 h⟩
  have inj : Function.Injective r := by
    intro i j hij
    have hk : K i = K j := le_antisymm
      (le_of_not_gt fun h => (mono h).ne hij.symm)
      (le_of_not_gt fun h => (mono h).ne hij)
    have hu : u i = u j := le_antisymm
      (le_of_not_gt fun h => (inc h).ne hk.symm)
      (le_of_not_gt fun h => (inc h).ne hk)
    unfold K at hk
    rw [hu] at hk
    exact Fin.ext (Nat.add_left_cancel hk)
  exact ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨inj,rfl⟩),
    fun _ _ h => mono (inc h)⟩

abbrev Vote (n d : ℕ) := Fin d → Equiv.Perm (Fin n)
abbrev Cell (d s : ℕ) := Fin d → Fin s
abbrev Table (n d s : ℕ) := Fin n → Cell d s

noncomputable def ranking (y : Table n d s) : Vote n d :=
  fun v => Classical.choose (ordered (fun i => (y i v).val))

theorem ranking_lt (y : Table n d s) (i j : Fin n) (v : Fin d)
    (h : y i v < y j v) : ranking y v i < ranking y v j :=
  Classical.choose_spec (ordered (fun i => (y i v).val)) i j h

def shuffle (p : Vote n d) : Equiv.Perm (Table n d s) where
  toFun y i v := y (p v i) v
  invFun y i v := y ((p v).symm i) v
  left_inv y := by funext i v; simp
  right_inv y := by funext i v; simp

private lemma bernoulli (a t : ℕ) :
    a^(t+1) + (t+1)*a^t ≤ (a+1)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ ≤ (a^(t+1) + (t+1)*a^t)*(a+1) := by
        rw [pow_succ a (t+1), pow_succ a t]
        nlinarith [Nat.zero_le ((t+1)*a^t)]
      _ ≤ _ := by rw [pow_succ (a+1) (t+1)]; exact Nat.mul_le_mul_right _ ih

/- Count the tables missing c as functions with values in the complement of c. -/
private theorem half_hit {C : Type} [Fintype C] [DecidableEq C] (hc : Fintype.card C = n)
    (c : C) :
    Fintype.card (Fin n → C) ≤ 2 *
      (∑ y : Fin n → C, if ∃ i, y i = c then 1 else 0) := by
  let E : {y : Fin n → C // ¬ ∃ i, y i = c} ≃ (Fin n → {v : C // ¬ v = c}) :=
    { toFun := fun y i => ⟨y.val i, fun h => y.property ⟨i,h⟩⟩
      invFun := fun f => ⟨fun i => (f i).val, fun ⟨i,h⟩ => (f i).property h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e := Fintype.card_congr E
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
    hc, Fintype.card_subtype] at e
  simp only [filter_eq', mem_univ, ite_true, card_singleton] at e
  have tot := card_filter_add_card_filter_not (s:=univ)
    (fun y : Fin n → C => ∃ i, y i = c)
  rw [e, card_univ, Fintype.card_fun, Fintype.card_fin, hc] at tot
  rw [Fintype.card_fun, Fintype.card_fin, hc, ← card_filter]
  have pos : 0 < n := hc ▸ Fintype.card_pos_iff.mpr ⟨c⟩
  have aux : 2 * (n-1)^n ≤ n^n := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp only [Nat.succ_sub_one]
    have hh := bernoulli a a
    rw [pow_succ a a] at hh ⊢
    change 2*(a^a*a) ≤ (a+1)^(a+1)
    linarith only [Nat.zero_le (a^a),hh]
  omega

noncomputable def hits (x : Fin m → Cell d s) (y : Table n d s) : ℕ :=
  (univ.filter fun i => ∃ j, y j = x i).card

theorem sum_hits (x : Fin m → Cell d s) (hn : s^d = n) :
    m * Fintype.card (Table n d s) ≤ 2 * ∑ y : Table n d s, hits x y := by
  have hc : Fintype.card (Cell d s) = n := by simp [Cell,hn]
  simp only [hits,card_filter]
  rw [sum_comm,mul_sum]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s:=univ) (fun i _ => half_hit hc (x i))

end MajorityProof


/- ## Transitive subsets and their expected maximum size -/

open Arxiv.«2603.04174»
open Finset
namespace MajorityProof

variable {n k s m : ℕ}

private theorem asymm (hk : 1 ≤ k) (p : Vote n (2*k-1)) (i j : Fin n)
    (a : Beats p i j) (b : Beats p j i) : False := by
  let A := univ.filter fun v => p v i < p v j
  let B := univ.filter fun v => p v j < p v i
  have hd : Disjoint A B := by
    rw [disjoint_left]
    exact fun _ ha hb => lt_asymm (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint hd,Fintype.card_fin] at h
  change k ≤ A.card at a
  change k ≤ B.card at b
  omega

private theorem max_bound (p : Vote n (2*k-1)) : maxTransitiveSize p ≤ n := by
  apply csSup_le
  · exact ⟨0,∅,by simp [IsTransitiveSet],rfl⟩
  · rintro _ ⟨S,_,rfl⟩
    simpa using card_le_univ S

private theorem ordered_subset (hk : 1 ≤ k) (p : Vote n (2*k-1))
    (I : Finset (Fin m)) (a : I → Fin n)
    (ha : ∀ i j : I, i.val < j.val → Beats p (a i) (a j)) :
    I.card ≤ maxTransitiveSize p := by
  have back (i j : I) (b : Beats p (a i) (a j)) : i.val < j.val := by
    rcases lt_trichotomy i.val j.val with z | z | z
    · exact z
    · have e : i = j := Subtype.ext z
      subst j
      exact (asymm hk p _ _ b b).elim
    · exact (asymm hk p _ _ b (ha j i z)).elim
  have inj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with z | z | z
    · have h := ha i j z
      rw [hij] at h
      exact (asymm hk p _ _ h h).elim
    · exact Subtype.ext z
    · have h := ha j i z
      rw [hij] at h
      exact (asymm hk p _ _ h h).elim
  have tr : IsTransitiveSet p (univ.image a) := by
    intro u hu v hv w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨l,_,rfl⟩ := mem_image.mp hw
    exact fun b c => ha i l (lt_trans (back i j b) (back j l c))
  apply le_csSup
  · refine ⟨n,?_⟩
    rintro _ ⟨S,_,rfl⟩
    simpa using card_le_univ S
  · exact ⟨_,tr,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]⟩

private theorem hit_bound (hk : 1 ≤ k) (x : Fin m → Cell (2*k-1) s)
    (hx : ∀ i j, i < j → 2*k-1 < 2 * (univ.filter fun v => x i v < x j v).card)
    (y : Table n (2*k-1) s) (p : Vote n (2*k-1)) :
    hits x (shuffle p y) ≤ maxTransitiveSize (ranking y * p) := by
  let I := univ.filter fun i => ∃ j, shuffle p y j = x i
  have he (i : I) : ∃ j, shuffle p y j = x i.val := (mem_filter.mp i.property).2
  choose a ha using he
  apply ordered_subset hk _ I a
  intro i j hij
  unfold Beats
  have h0 := hx i.val j.val hij
  apply le_trans (show k ≤ (univ.filter fun v => x i.val v < x j.val v).card by omega)
  apply card_le_card
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hh := (mem_filter.mp hv).2
  rw [← ha i,← ha j] at hh
  exact ranking_lt y (p v (a i)) (p v (a j)) v hh

/- Sum over tables and permutations in two orders. Fixing the table makes ranks
   uniform over votes. Fixing the permutations just permutes the set of tables. -/
theorem grid_average (hk : 1 ≤ k) (hs : 0 < s) (g : Grid m (2*k-1) s) :
    m * Fintype.card (Vote (s^(2*k-1)) (2*k-1)) ≤
    2 * ∑ p : Vote (s^(2*k-1)) (2*k-1), maxTransitiveSize p := by
  obtain ⟨c,hc,ho⟩ := g
  let x : Fin m → Cell (2*k-1) s := fun i v => ⟨c i v,hc i v⟩
  let V := Vote (s^(2*k-1)) (2*k-1)
  let T := Table (s^(2*k-1)) (2*k-1) s
  have h (p : V) : m * Fintype.card T ≤
      2 * ∑ y : T, maxTransitiveSize (ranking y * p) := by
    have z := sum_hits (n:=s^(2*k-1)) x rfl
    rw [← Equiv.sum_comp (shuffle p) (hits x)] at z
    exact le_trans z (Nat.mul_le_mul_left _ (sum_le_sum fun y _ => hit_bound hk x ho y p))
  have step := sum_le_sum (s:=univ) (fun p _ => h p)
  have key (y : T) : (∑ p : V, maxTransitiveSize (ranking y * p)) =
      ∑ p : V, maxTransitiveSize p :=
    Equiv.sum_comp (Equiv.mulLeft (ranking y)) maxTransitiveSize
  conv at step => rhs; rw [← mul_sum, sum_comm]
  simp only [key,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at step
  let _ : NeZero s := ⟨hs.ne'⟩
  have tp : 0 < Fintype.card T := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ tp
  change Fintype.card T * (m * Fintype.card V) ≤ Fintype.card T *
    (2 * ∑ p : V, maxTransitiveSize p)
  linarith only [step]

theorem grid_expectation (hk : 1 ≤ k) (hs : 0 < s) (g : Grid m (2*k-1) s) :
    (m : ℝ)/2 ≤ expectedMaxTransitiveSize (s^(2*k-1)) k := by
  let V := Vote (s^(2*k-1)) (2*k-1)
  have vp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos (α:=V))
  unfold expectedMaxTransitiveSize
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<2) vp,mul_comm _ (2:ℝ)]
  exact_mod_cast grid_average hk hs g

theorem expect_le (n k : ℕ) : expectedMaxTransitiveSize n k ≤ n := by
  let V := Vote n (2*k-1)
  have vp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos (α:=V))
  unfold expectedMaxTransitiveSize
  apply (div_le_iff₀ vp).mpr
  calc
    _ ≤ ∑ _p : V, (n:ℝ) := sum_le_sum (fun p _ => by exact_mod_cast max_bound p)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

end MajorityProof


/- ## The contradiction to a uniform inverse-linear bound -/

open Arxiv.«2603.04174»
namespace MajorityProof

/- Raise both sides to the kth power to avoid logarithms. -/
private theorem scale_test {R B m k t : ℕ}
    (hk : 1 ≤ k) (hB : 2 ≤ B) (ht : 1 ≤ t) (hm : 2 * B^(2*R) < m) :
    ((((B^t)^(2*k-1) : ℕ):ℝ) ^ ((R:ℝ)/k)) < ((m^t:ℕ):ℝ)/2 := by
  let n := (B^t)^(2*k-1)
  let z := (B^(2*R))^t
  have a : n^R ≤ z^k := by
    dsimp [n,z]
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    calc
      t*((2*k-1)*R) ≤ t*((2*k)*R) :=
        Nat.mul_le_mul_left t (Nat.mul_le_mul_right R (Nat.sub_le _ _))
      _ = (2*R)*(t*k) := by ring
  have b : 2*z < m^t := by
    have h2 : 2 ≤ 2^t := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
    apply lt_of_le_of_lt (Nat.mul_le_mul_right z h2)
    unfold z
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left hm (by omega)
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have c : (n:ℝ) ^ ((R:ℝ)/k) ≤ (z:ℝ) := by
    by_contra! bad
    have eq : ((n:ℝ) ^ ((R:ℝ)/k)) ^ k = (n:ℝ)^R := by
      rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hk0, Real.rpow_natCast]
    have gt := pow_lt_pow_left₀ bad (by positivity) (show k ≠ 0 by omega)
    rw [eq] at gt
    exact (not_lt_of_ge (show (n:ℝ)^R ≤ (z:ℝ)^k by exact_mod_cast a)) gt
  apply lt_of_le_of_lt c
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact_mod_cast b

theorem exponent_lower {R B m k : ℕ} (hk : 1 ≤ k) (hB : 2 ≤ B)
    (hm : 2 * B^(2*R) < m) (g : Grid m (2*k-1) B) :
    (R:ℝ) / k ≤ growthExponent k := by
  unfold growthExponent
  apply le_csInf
  · refine ⟨1,0,fun n _ => ?_⟩
    rw [Real.rpow_one]
    exact expect_le n k
  · rintro α ⟨N, hN⟩
    by_contra! bad
    let t := N+1
    let n := (B^t)^(2*k-1)
    have ht : 1 ≤ t := by unfold t; omega
    have hn : t ≤ n := by
      have h₁ : t ≤ B^t := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hB t)
      have h₂ : 1 ≤ 2*k-1 := by omega
      have h₃ : 0 < B^t := by omega
      exact h₁.trans (by simpa using Nat.pow_le_pow_right h₃ h₂)
    have hu : expectedMaxTransitiveSize n k ≤ (n:ℝ) ^ ((R:ℝ)/k) :=
      (hN n (by unfold t at hn; omega)).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (ht.trans hn)) bad.le)
    have hp := grid_pow g (by omega) t
    have hl := grid_expectation hk (Nat.pow_pos (by omega : 0 < B)) hp
    exact (not_lt_of_ge (hl.trans hu)) (scale_test hk hB ht hm)

/-- Negation of Shapira and Yuster, Conjecture 1.4. -/
theorem not_growthExponent_isBigO :
    ¬ (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → growthExponent k ≤ C / k) := by
  rintro ⟨C,hC⟩
  obtain ⟨R,hR⟩ := exists_nat_gt C
  obtain ⟨k,m,B,hk,hB,hm,g⟩ := large_grid R
  have h := (exponent_lower hk hB hm g).trans (hC k hk)
  exact (not_lt_of_ge h) (div_lt_div_of_pos_right hR (by exact_mod_cast (show 0 < k by omega)))

end MajorityProof
