/- SPDX-License-Identifier: MIT -/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Set.Card
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Wowii354Family
open SimpleGraph
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

inductive V (m : ℕ)
  | hub | tail
  | group (i : Fin (m+2))
  | u (i : Fin (m+2)) (b : Bool)
  | a (i : Fin (m+2)) (b : Bool)
  | x (i : Fin (m+2)) (b : Bool)
  | d (i : Fin (m+2)) (b : Bool)
  | leaf (i : Fin (m+2)) (b : Bool)
  deriving DecidableEq, Fintype

open V

variable {m : ℕ}

def special (i : Fin (m+2)) (b : Bool) : Prop := i = 0 ∧ b = false
instance (i : Fin (m+2)) (b : Bool) : Decidable (special i b) :=
  inferInstanceAs (Decidable (i = 0 ∧ b = false))

def par : V m → V m
  | hub => hub
  | tail => d 0 false
  | group _ => hub
  | u i _ => group i
  | a i b => u i b
  | x i b => a i b
  | d i b => x i b
  | leaf i b => a i b

def G (m : ℕ) : SimpleGraph (V m) where
  Adj v w := v ≠ w ∧ (par v = w ∨ par w = v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _b h => h.1 rfl⟩

instance : DecidableRel (G m).Adj := fun v w =>
  inferInstanceAs (Decidable (v ≠ w ∧ (par v = w ∨ par w = v)))

@[simp] theorem adj_hub (v : V m) : (G m).Adj hub v ↔ ∃ i, v = group i := by
  cases v <;> simp [G, par]
@[simp] theorem adj_tail (v : V m) : (G m).Adj tail v ↔ v = d 0 false := by
  cases v <;> simp [G, par, and_comm, eq_comm]
@[simp] theorem adj_group (i : Fin (m+2)) (v : V m) :
    (G m).Adj (group i) v ↔ v = hub ∨ ∃ b, v = u i b := by
  cases v <;> simp [G, par, and_comm, eq_comm]
@[simp] theorem adj_u (i : Fin (m+2)) (b : Bool) (v : V m) :
    (G m).Adj (u i b) v ↔ v = group i ∨ v = a i b := by
  cases v <;> simp [G, par, and_comm, eq_comm]
@[simp] theorem adj_a (i : Fin (m+2)) (b : Bool) (v : V m) :
    (G m).Adj (a i b) v ↔ v = u i b ∨ v = x i b ∨ v = leaf i b := by
  cases v <;> simp [G, par, and_comm, eq_comm]
@[simp] theorem adj_x (i : Fin (m+2)) (b : Bool) (v : V m) :
    (G m).Adj (x i b) v ↔ v = a i b ∨ v = d i b := by
  cases v <;> simp [G, par, and_comm, eq_comm]
@[simp] theorem adj_d (i : Fin (m+2)) (b : Bool) (v : V m) :
    (G m).Adj (d i b) v ↔ v = x i b ∨ (special i b ∧ v = tail) := by
  cases v <;> simp [G, par, special, and_comm, eq_comm]
@[simp] theorem adj_leaf (i : Fin (m+2)) (b : Bool) (v : V m) :
    (G m).Adj (leaf i b) v ↔ v = a i b := by
  cases v <;> simp [G, par, and_comm, eq_comm]

theorem reaches_hub (v : V m) : (G m).Reachable v hub := by
  have hg (i : Fin (m+2)) : (G m).Reachable (group i) hub :=
    (show (G m).Adj (group i) hub by simp).reachable
  have hu (i : Fin (m+2)) (b : Bool) : (G m).Reachable (u i b) hub :=
    (show (G m).Adj (u i b) (group i) by simp).reachable.trans (hg i)
  have ha (i : Fin (m+2)) (b : Bool) : (G m).Reachable (a i b) hub :=
    (show (G m).Adj (a i b) (u i b) by simp).reachable.trans (hu i b)
  have hx (i : Fin (m+2)) (b : Bool) : (G m).Reachable (x i b) hub :=
    (show (G m).Adj (x i b) (a i b) by simp).reachable.trans (ha i b)
  have hd (i : Fin (m+2)) (b : Bool) : (G m).Reachable (d i b) hub :=
    (show (G m).Adj (d i b) (x i b) by simp).reachable.trans (hx i b)
  cases v with
  | hub => exact .rfl
  | tail => exact (show (G m).Adj tail (d 0 false) by simp).reachable.trans (hd 0 false)
  | group i => exact hg i
  | u i b => exact hu i b
  | a i b => exact ha i b
  | x i b => exact hx i b
  | d i b => exact hd i b
  | leaf i b => exact (show (G m).Adj (leaf i b) (a i b) by simp).reachable.trans (ha i b)

theorem connected (m : ℕ) : (G m).Connected := by
  refine (connected_iff _).2 ⟨?_, ⟨hub⟩⟩
  intro v w
  exact (reaches_hub v).trans (reaches_hub w).symm


def depth : V m → ℕ
  | hub => 0 | group _ => 1 | u .. => 2 | a .. => 3
  | x .. => 4 | leaf .. => 4 | d .. => 5 | tail => 6

theorem depth_par (v : V m) (h : v ≠ hub) : depth (par v) + 1 = depth v := by
  cases v <;> simp_all [depth, par]

theorem adj_parent (v : V m) (h : v ≠ hub) : (G m).Adj v (par v) := by
  refine ⟨?_, Or.inl rfl⟩
  intro e
  have := depth_par v h
  rw [← e] at this
  omega

theorem card_edges (m : ℕ) :
    (G m).edgeFinset.card = (Finset.univ : Finset (V m)).card - 1 := by
  let S : Finset (V m) := Finset.univ.erase hub
  let f (v : V m) : Sym2 (V m) := s(v, par v)
  have hI : Set.InjOn f (S : Set (V m)) := by
    intro v hv w hw he
    have hv' : v ≠ hub := (Finset.mem_erase.mp hv).1
    have hw' : w ≠ hub := (Finset.mem_erase.mp hw).1
    rcases Sym2.eq_iff.mp he with h | ⟨h₁,h₂⟩
    · exact h.1
    · have hvd := depth_par v hv'
      have hwd := depth_par w hw'
      rw [h₂] at hvd
      rw [← h₁] at hwd
      omega
  have hS : (G m).edgeFinset = S.image f := by
    ext e
    induction e using Sym2.ind with
    | _ v w =>
      rw [mem_edgeFinset, mem_edgeSet, Finset.mem_image]
      constructor
      · rintro ⟨hvw,hp|hp⟩
        · have hn : v ≠ hub := by
            rintro rfl
            exact hvw hp
          exact ⟨v, Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩, by simp [f, hp]⟩
        · have hn : w ≠ hub := by
            rintro rfl
            exact hvw hp.symm
          exact ⟨w, Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩,
            by simp [f, hp, Sym2.eq_swap]⟩
      · rintro ⟨z, hz, he⟩
        rw [← mem_edgeSet, ← he]
        change s(z, par z) ∈ (G m).edgeSet
        rw [mem_edgeSet]
        exact adj_parent z (Finset.mem_erase.mp hz).1
  rw [hS, Finset.card_image_of_injOn hI, Finset.card_erase_of_mem (Finset.mem_univ _)]

theorem tree (m : ℕ) : (G m).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connected m, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have he : Fintype.card (G m).edgeSet = (G m).edgeFinset.card := by
    simpa using Fintype.card_coe (G m).edgeFinset
  rw [he, card_edges, Finset.card_univ]
  have h : 0 < Fintype.card (V m) := Fintype.card_pos_iff.mpr ⟨hub⟩
  omega


abbrev Arm (m : ℕ) := Fin (m+2) × Bool
abbrev A (p : Arm m) : V m := a p.1 p.2
abbrev X (p : Arm m) : V m := x p.1 p.2

theorem inj_A : Function.Injective (A (m := m)) := by
  intro p q h
  simpa [Prod.ext_iff] using h
theorem inj_X : Function.Injective (X (m := m)) := by
  intro p q h
  simpa [Prod.ext_iff] using h

def total (S : Finset (V m)) : Prop :=
  ∀ v, ∃ w ∈ S, (G m).Adj v w

def as (m : ℕ) : Finset (V m) := Finset.univ.image A
def xs (m : ℕ) : Finset (V m) := Finset.univ.image X
def forcedX (m : ℕ) : Finset (V m) := xs m |>.erase (x 0 false)

@[simp] theorem mem_as (v : V m) : v ∈ as m ↔ ∃ i b, v = a i b := by
  simp only [as, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor <;> rintro ⟨i,b,h⟩ <;> exact ⟨i,b,h.symm⟩
@[simp] theorem mem_xs (v : V m) : v ∈ xs m ↔ ∃ i b, v = x i b := by
  simp only [xs, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor <;> rintro ⟨i,b,h⟩ <;> exact ⟨i,b,h.symm⟩

theorem card_as (m : ℕ) : (as m).card = 2*(m+2) := by
  simp [as, Finset.card_image_of_injective _ inj_A, Fintype.card_prod, Nat.mul_comm]
theorem card_xs (m : ℕ) : (xs m).card = 2*(m+2) := by
  simp [xs, Finset.card_image_of_injective _ inj_X, Fintype.card_prod, Nat.mul_comm]
theorem card_forcedX (m : ℕ) : (forcedX m).card = 2*(m+2)-1 := by
  rw [forcedX, Finset.card_erase_of_mem (by simp), card_xs]

theorem disj_ax (m : ℕ) : Disjoint (as m) (xs m) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨i,b,rfl⟩ := mem_as v |>.mp hv
  simp at hw

def solution (m : ℕ) : Finset (V m) := insert hub (insert (group 0) (insert (d 0 false) (as m ∪ xs m)))

theorem solution_total (m : ℕ) : total (solution m) := by
  intro v
  cases v with
  | hub => exact ⟨group 0, by simp [solution], by simp⟩
  | tail => exact ⟨d 0 false, by simp [solution], by simp⟩
  | group i => exact ⟨hub, by simp [solution], by simp⟩
  | u i b => exact ⟨a i b, by simp [solution], by simp⟩
  | a i b => exact ⟨x i b, by simp [solution], by simp⟩
  | x i b => exact ⟨a i b, by simp [solution], by simp⟩
  | d i b => exact ⟨x i b, by simp [solution], by simp⟩
  | leaf i b => exact ⟨a i b, by simp [solution], by simp⟩

theorem solution_card (m : ℕ) : (solution m).card = 4*(m+2)+3 := by
  unfold solution
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint (disj_ax m),
      card_as, card_xs]
  omega


theorem edist_hub_le_depth (v : V m) : (G m).edist hub v ≤ (depth v : ℕ∞) := by
  have step : ∀ n, ∀ w : V m, depth w = n → (G m).edist hub w ≤ (depth w : ℕ∞) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hn
      by_cases h : w = hub
      · simp [h]
      · have hd := depth_par w h
        have hlt : depth (par w) < n := by omega
        have hstep := (G m).edist_triangle (u := hub) (v := par w) (w := w)
        rw [edist_eq_one_iff_adj.mpr (adj_parent w h).symm] at hstep
        apply hstep.trans
        calc
          (G m).edist hub (par w) + 1 ≤ (depth (par w) : ℕ∞) + 1 :=
            add_le_add (ih _ hlt _ rfl) le_rfl
          _ = (depth w : ℕ∞) := by exact_mod_cast hd
  exact step _ _ rfl

theorem depth_le_of_ne_tail (v : V m) (h : v ≠ tail) : depth v ≤ 5 := by
  cases v <;> simp_all [depth]

theorem edist_group0_tail : (G m).edist (group 0) tail ≤ 5 := by
  let w : (G m).Walk (group 0) tail :=
    .cons (by simp : (G m).Adj (group 0) (u 0 false))
     (.cons (by simp : (G m).Adj (u 0 false) (a 0 false))
      (.cons (by simp : (G m).Adj (a 0 false) (x 0 false))
       (.cons (by simp : (G m).Adj (x 0 false) (d 0 false))
        (.cons (by simp [special] : (G m).Adj (d 0 false) tail) .nil))))
  exact w.edist_le

theorem ecc_hub (m : ℕ) : (G m).eccent hub ≤ 6 := by
  rw [eccent_le_iff]
  intro v
  apply (edist_hub_le_depth v).trans
  exact_mod_cast (show depth v ≤ 6 by cases v <;> simp [depth])

theorem ecc_group0 (m : ℕ) : (G m).eccent (group 0) ≤ 6 := by
  rw [eccent_le_iff]
  intro v
  by_cases h : v = tail
  · subst v
    exact (edist_group0_tail (m := m)).trans (by norm_num)
  · have htr := (G m).edist_triangle (u := group 0) (v := hub) (w := v)
    have hgh : (G m).Adj (group 0) hub := by simp
    rw [edist_eq_one_iff_adj.mpr hgh] at htr
    have hh := (edist_hub_le_depth v).trans (show (depth v : ℕ∞) ≤ 5 by
      exact_mod_cast depth_le_of_ne_tail v h)
    exact htr.trans (show 1 + (G m).edist hub v ≤ 6 from
      (add_le_add le_rfl hh).trans (by norm_num))

def fTail : V m → ℕ
  | tail => 0
  | hub => 6
  | group i => if i = 0 then 5 else 7
  | u i b => if i = 0 then (if b then 6 else 4) else 8
  | a i b => if i = 0 then (if b then 7 else 3) else 9
  | x i b => if i = 0 then (if b then 8 else 2) else 10
  | d i b => if i = 0 then (if b then 9 else 1) else 11
  | leaf i b => if i = 0 then (if b then 8 else 4) else 10

def fOther : V m → ℕ
  | tail => 11
  | hub => 5
  | group i => if i = 1 then 4 else 6
  | u i b => if i = 1 then (if b then 5 else 3) else 7
  | a i b => if i = 1 then (if b then 6 else 2) else 8
  | x i b => if i = 1 then (if b then 7 else 1) else 9
  | d i b => if i = 1 then (if b then 8 else 0) else 10
  | leaf i b => if i = 1 then (if b then 7 else 3) else 9

private theorem zero_ne_one (m : ℕ) : (0 : Fin (m+2)) ≠ 1 := by
  intro h
  have he := congrArg Fin.val h
  change 0 = 1 at he
  omega

private theorem fTail_par (v : V m) :
    fTail (par v) ≤ fTail v + 1 ∧ fTail v ≤ fTail (par v) + 1 := by
  cases v <;> simp only [par, fTail] <;> (try split_ifs) <;> simp_all
private theorem fOther_par (v : V m) :
    fOther (par v) ≤ fOther v + 1 ∧ fOther v ≤ fOther (par v) + 1 := by
  cases v <;> simp only [par, fOther] <;> (try split_ifs) <;> simp_all

theorem edist_label_lower (f : V m → ℕ) (r : V m) (hz : f r = 0)
    (hs : ∀ v, f (par v) ≤ f v+1 ∧ f v ≤ f (par v)+1) (v : V m) :
    (f v : ℕ∞) ≤ (G m).edist r v := by
  have hadj {v w : V m} (h : (G m).Adj v w) : f w ≤ f v+1 := by
    rcases h.2 with hp | hp
    · rw [← hp]
      exact (hs v).1
    · rw [← hp]
      exact (hs w).2
  have along {v w : V m} (p : (G m).Walk v w) : f w ≤ f v + p.length := by
    induction p with
    | nil => simp
    | @cons a b c h p ih =>
      have := hadj h
      simp only [Walk.length_cons]
      omega
  obtain ⟨p, hp⟩ := (connected m r v).exists_walk_length_eq_edist
  have hy := along p
  rw [hz, zero_add] at hy
  rw [← hp]
  exact_mod_cast hy

theorem fTail_lower (v : V m) : (fTail v : ℕ∞) ≤ (G m).eccent v := by
  have he := edist_label_lower fTail tail rfl fTail_par v
  rw [edist_comm] at he
  exact he.trans edist_le_eccent
theorem fOther_lower (v : V m) : (fOther v : ℕ∞) ≤ (G m).eccent v := by
  have he := edist_label_lower fOther (d 1 false) (by simp [fOther]) fOther_par v
  rw [edist_comm] at he
  exact he.trans edist_le_eccent

theorem center_eq (m : ℕ) : (G m).center = {hub, group 0} := by
  have hl : ∀ v : V m, 6 ≤ (G m).eccent v := by
    intro v
    cases v with
    | hub => exact fTail_lower hub
    | tail => exact (by decide : (6 : ℕ∞) ≤ 11).trans (fOther_lower tail)
    | group i | u i _ | a i _ | x i _ | d i _ | leaf i _ =>
      by_cases hi : i = 0
      · subst i
        apply le_trans _ (fOther_lower _)
        norm_num [fOther]
      · apply le_trans _ (fTail_lower _)
        norm_num [fTail,hi]
  have hr : (G m).radius = 6 := by
    apply le_antisymm (radius_le_eccent.trans (ecc_hub m))
    exact le_iInf hl
  ext v
  rw [mem_center_iff, hr]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    have h1 : (fTail v : ℕ∞) ≤ 6 := hv ▸ fTail_lower v
    have h2 : (fOther v : ℕ∞) ≤ 6 := hv ▸ fOther_lower v
    have h1' : fTail v ≤ 6 := by exact_mod_cast h1
    have h2' : fOther v ≤ 6 := by exact_mod_cast h2
    cases v with
    | hub => exact Or.inl rfl
    | tail => simp [fOther] at h2'
    | group i =>
      by_cases hi : i = 0
      · subst i
        exact Or.inr rfl
      · simp [fTail,hi] at h1'
    | u i _ | a i _ | x i _ | d i _ | leaf i _ =>
      by_cases hi : i = 0
      · subst i
        simp [fOther] at h2'
      · simp [fTail,hi] at h1'
  · rintro (rfl | rfl)
    · exact le_antisymm (ecc_hub m) (hl _)
    · exact le_antisymm (ecc_group0 m) (hl _)

def ds (m : ℕ) : Finset (V m) := Finset.univ.image (fun p : Arm m => d p.1 p.2)
def groups (m : ℕ) : Finset (V m) := Finset.univ.image group

@[simp] theorem mem_ds (v : V m) : v ∈ ds m ↔ ∃ i b, v = d i b := by
  simp only [ds, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor <;> rintro ⟨i,b,h⟩ <;> exact ⟨i,b,h.symm⟩
@[simp] theorem mem_groups (v : V m) : v ∈ groups m ↔ ∃ i, v = group i := by
  simp only [groups, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨i,h⟩ <;> exact ⟨i,h.symm⟩

theorem card_groups (m : ℕ) : (groups m).card = m+2 := by
  rw [groups, Finset.card_image_of_injective _ (by intro i j h; simpa using h), Finset.card_univ]
  simp

theorem card_ds (m : ℕ) : (ds m).card = 2*(m+2) := by
  have hj : Function.Injective (fun p : Arm m => d p.1 p.2) := by intro p q h; simpa [Prod.ext_iff] using h
  simp [ds, Finset.card_image_of_injective _ hj, Fintype.card_prod, Nat.mul_comm]

def nearFin : V m → Finset (V m)
  | hub => groups m
  | tail => {d 0 false}
  | group i => {hub, u i false, u i true}
  | u i b => {group i, a i b}
  | a i b => {u i b, x i b, leaf i b}
  | x i b => {a i b, d i b}
  | d i b => if special i b then {x i b, tail} else {x i b}
  | leaf i b => {a i b}

theorem adj_iff_mem_nearFin (v w : V m) :
    (G m).Adj v w ↔ w ∈ nearFin v := by
  cases v <;> simp [nearFin, Bool.exists_bool]
  split_ifs <;> simp_all

theorem neighborFin_eq (v : V m) : (G m).neighborFinset v = nearFin v := by
  ext w
  simpa using adj_iff_mem_nearFin v w

def D2 : V m → Prop
  | hub => m = 0
  | tail => False
  | group _ => False
  | u .. => True
  | a .. => False
  | x .. => True
  | d i b => special i b
  | leaf .. => False

theorem degree_two_iff (v : V m) : (G m).degree v = 2 ↔ D2 v := by
  change ((G m).neighborFinset v).card = 2 ↔ _
  rw [neighborFin_eq]
  cases v <;> simp [nearFin, D2, card_groups, Finset.card_insert_of_notMem]
  split_ifs <;> simp_all [Finset.card_insert_of_notMem]

def nearSet (m : ℕ) : Set (V m) := {v | ∃ w, (G m).degree w = 2 ∧ (G m).Adj w v}

def inNear : V m → Prop
  | hub => False
  | tail => True
  | group _ => True
  | u .. => False
  | a .. => True
  | x i b => special i b
  | d .. => True
  | leaf .. => False

theorem mem_nearSet (v : V m) : v ∈ nearSet m ↔ inNear v := by
  simp only [nearSet, Set.mem_ofPred_eq, degree_two_iff]
  constructor
  · rintro ⟨w,hd,ha⟩
    cases w with
    | hub =>
      obtain ⟨i,rfl⟩ := (adj_hub v).1 ha
      trivial
    | tail => exact hd.elim
    | group i => exact hd.elim
    | u i b =>
      rcases (adj_u i b v).1 ha with rfl|rfl <;> trivial
    | a i b => exact hd.elim
    | x i b =>
      rcases (adj_x i b v).1 ha with rfl|rfl <;> trivial
    | d i b =>
      rcases (adj_d i b v).1 ha with rfl|⟨_,rfl⟩
      · exact hd
      · trivial
    | leaf i b => exact hd.elim
  · intro h
    cases v with
    | hub => exact h.elim
    | tail => exact ⟨d 0 false, by simp [D2, special], by simp [special]⟩
    | group i => exact ⟨u i false, by simp [D2], by simp⟩
    | u i b => exact h.elim
    | a i b => exact ⟨u i b, by simp [D2], by simp⟩
    | x i b => exact ⟨d i b, h, by simp⟩
    | d i b => exact ⟨x i b, by simp [D2], by simp⟩
    | leaf i b => exact h.elim

def reps (m : ℕ) : Finset (V m) := (groups m ∪ as m) ∪ (ds m |>.erase (d 0 false))

theorem card_reps (m : ℕ) : (reps m).card = 5*(m+2)-1 := by
  have h1 : Disjoint (groups m) (as m) := by
    rw [Finset.disjoint_left]
    intro v hv ha
    obtain ⟨i,rfl⟩ := mem_groups v |>.mp hv
    simp at ha
  have h2 : Disjoint (groups m ∪ as m) (ds m |>.erase (d 0 false)) := by
    rw [Finset.disjoint_left]
    intro v hv hd
    obtain ⟨i,b,rfl⟩ := mem_ds v |>.mp (Finset.mem_erase.mp hd).2
    simp at hv
  rw [reps, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
    Finset.card_erase_of_mem (by simp), card_groups, card_as, card_ds]
  omega

def rep : V m → V m
  | tail => a 0 false
  | x i b => if special i b then a 0 false else x i b
  | d i b => if special i b then a 0 false else d i b
  | v => v

theorem rep_reps (v : V m) (hv : v ∈ nearSet m) : rep v ∈ reps m := by
  rw [mem_nearSet] at hv
  cases v with
  | hub => exact hv.elim
  | tail => simp [rep,reps]
  | group i => simp [rep,reps]
  | u i b => exact hv.elim
  | a i b => simp [rep,reps]
  | x i b => simp [rep,reps,show special i b from hv]
  | d i b =>
    by_cases h : special i b
    · simp [rep,reps,h]
    · have hne : d i b ≠ d (m := m) 0 false := by simpa [special] using h
      simp [rep,reps,h,hne,Finset.mem_erase]
  | leaf i b => exact hv.elim
theorem rep_fixed (v : V m) (hv : v ∈ reps m) : rep v = v := by
  cases v <;> try simp_all [rep,reps]
  case d i b =>
    have hd : d i b ∈ (ds m).erase (d 0 false) := by simpa [reps] using hv
    have hne := (Finset.mem_erase.mp hd).1
    have hn : ¬special i b := by simpa [special] using hne
    simp [rep,hn]
theorem reps_subset (v : V m) (hv : v ∈ reps m) : v ∈ nearSet m := by
  rw [mem_nearSet]
  cases v <;> simp_all [reps, inNear]
theorem rep_adj_eq (v w : V m) (hv : v ∈ nearSet m) (hw : w ∈ nearSet m)
    (h : (G m).Adj v w) : rep v = rep w := by
  rw [mem_nearSet] at hv hw
  cases v with
  | hub => exact hv.elim
  | tail =>
    obtain rfl := (adj_tail w).1 h
    simp [rep, special]
  | group i =>
    rcases (adj_group i w).1 h with rfl|⟨b,rfl⟩ <;> exact hw.elim
  | u i b => exact hv.elim
  | a i b =>
    rcases (adj_a i b w).1 h with rfl|rfl|rfl
    · exact hw.elim
    · obtain ⟨rfl,rfl⟩ := hw
      simp [rep, special]
    · exact hw.elim
  | x i b =>
    obtain ⟨rfl,rfl⟩ := hv
    rcases (adj_x 0 false w).1 h with rfl|rfl <;> simp [rep,special]
  | d i b =>
    rcases (adj_d i b w).1 h with rfl|⟨hh,rfl⟩
    · simp [rep, show special i b from hw]
    · simp [rep, hh]
  | leaf i b => exact hv.elim

def H (m : ℕ) := (G m).induce (nearSet m)

def label : (H m).ConnectedComponent → V m :=
  Quot.lift (fun v : nearSet m => rep v.val) (by
    intro v w h
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | @cons a b c hab p ih => exact (rep_adj_eq a.val b.val a.prop b.prop hab).trans ih)

theorem components_lower (m : ℕ) : 5*(m+2)-1 ≤ Nat.card (H m).ConnectedComponent := by
  have hin : Function.Injective (fun v : reps m =>
      (H m).connectedComponentMk ⟨v.val, reps_subset v.val v.prop⟩) := by
    intro u v he
    have h := congrArg label he
    change rep u.val = rep v.val at h
    rw [rep_fixed u.val u.prop, rep_fixed v.val v.prop] at h
    exact Subtype.ext h
  have hh := Nat.card_le_card_of_injective _ hin
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_reps] at hh
  exact hh
theorem card_center (m : ℕ) : Nat.card (G m).center = 2 := by
  rw [Nat.card_coe_set_eq, center_eq]
  exact Set.ncard_pair (by simp)

theorem family_unbounded_gap (K : ℕ) :
    ∃ m : ℕ, (G m).IsTree ∧
      Nat.card (G m).center = 2 ∧
      (∃ S : Finset (V m), total S ∧ S.card + K < Nat.card (H m).ConnectedComponent) := by
  refine ⟨K+3,tree _,card_center _,solution _,solution_total _,?_⟩
  rw [solution_card]
  exact (show 4*(K+3+2)+3+K < 5*(K+3+2)-1 by omega).trans_le (components_lower _)


def vertexEquiv (m : ℕ) : V m ≃ Bool ⊕ (Fin (m+2) × Fin 11) where
  toFun
  | hub => .inl false | tail => .inl true
  | group i => .inr (i,0)
  | u i b => .inr (i,if b then 2 else 1)
  | a i b => .inr (i,if b then 4 else 3)
  | x i b => .inr (i,if b then 6 else 5)
  | d i b => .inr (i,if b then 8 else 7)
  | leaf i b => .inr (i,if b then 10 else 9)
  invFun
  | .inl false => hub | .inl true => tail
  | .inr (i,j) => match j.val with
    | 0 => group i | 1 => u i false | 2 => u i true | 3 => a i false
    | 4 => a i true | 5 => x i false | 6 => x i true | 7 => d i false
    | 8 => d i true | 9 => leaf i false | _ => leaf i true
  left_inv v := by cases v <;> first | rfl | (cases ‹Bool› <;> rfl)
  right_inv v := by
    rcases v with b | ⟨i,j⟩
    · cases b <;> rfl
    · fin_cases j <;> rfl

theorem card_vertex (m : ℕ) : Fintype.card (V m) = 11*(m+2)+2 := by
  rw [Fintype.card_congr (vertexEquiv m)]
  simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_comm, Nat.add_comm]

theorem every_large_member (m : ℕ) (hm : 3 ≤ m) :
    (G m).IsTree ∧ Nat.card (G m).center = 2 ∧
    ∃ S : Finset (V m), total S ∧ S.card < Nat.card (H m).ConnectedComponent := by
  refine ⟨tree m,card_center m,solution m,solution_total m,?_⟩
  rw [solution_card]
  exact (show 4*(m+2)+3 < 5*(m+2)-1 by omega).trans_le (components_lower _)

/-- The published inequality, expressed for all total dominating sets after multiplying by 2. -/
def Catalogue354 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (T : SimpleGraph α) [DecidableRel T.Adj]
    (S : Finset α), T.IsTree → 2 < Fintype.card α →
    (∀ v, ∃ w ∈ S, T.Adj v w) →
    Nat.card T.center *
      Nat.card (T.induce {v | ∃ w, T.degree w = 2 ∧ T.Adj w v}).ConnectedComponent ≤ 2*S.card

theorem catalogue354_false : ¬Catalogue354 := by
  intro h
  have ht := h (V 3) (G 3) (solution 3) (tree 3) (by rw [card_vertex]; decide) (solution_total 3)
  change Nat.card (G 3).center * Nat.card (H 3).ConnectedComponent ≤ 2*(solution 3).card at ht
  rw [card_center, solution_card] at ht
  have hc := components_lower 3
  omega


end Wowii354Family
#print axioms Wowii354Family.family_unbounded_gap
#print axioms Wowii354Family.every_large_member
#print axioms Wowii354Family.catalogue354_false


namespace Wowii354Family
open SimpleGraph V
variable {m : ℕ}
theorem total_lower (S : Finset (V m)) (hS : total S) : 4*(m+2)+3 ≤ S.card := by
  have hA : as m ⊆ S := by
    intro v hv
    obtain ⟨i,b,rfl⟩ := mem_as v |>.mp hv
    obtain ⟨w,hw,ha⟩ := hS (leaf i b)
    rw [adj_leaf] at ha
    exact ha ▸ hw
  have hX : forcedX m ⊆ S := by
    intro v hv
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hv
    obtain ⟨i,b,rfl⟩ := mem_xs v |>.mp hx
    have hn : ¬special i b := by simpa [special] using hne
    obtain ⟨w,hw,ha⟩ := hS (d i b)
    rw [adj_d] at ha
    rcases ha with rfl | hh
    · exact hw
    · exact False.elim (hn hh.1)
  have hD : d (m := m) 0 false ∈ S := by
    obtain ⟨w,hw,ha⟩ := hS tail
    rw [adj_tail] at ha
    exact ha ▸ hw
  obtain ⟨p,hp,hpa⟩ := hS (d 0 false)
  have hp' : p = x 0 false ∨ p = tail := by simpa [special] using hpa
  obtain ⟨q,hq,hqa⟩ := hS hub
  obtain ⟨i,rfl⟩ := adj_hub q |>.mp hqa
  obtain ⟨r,hr,hra⟩ := hS (group 0)
  have hr' := adj_group (0 : Fin (m+2)) r |>.mp hra
  let F := as m ∪ forcedX m
  have hdF : d (m := m) 0 false ∉ F := by simp [F, forcedX]
  have hpF : p ∉ insert (d (m := m) 0 false) F := by
    rcases hp' with rfl|rfl <;> simp [F, forcedX]
  have hqF : group i ∉ insert p (insert (d (m := m) 0 false) F) := by
    rcases hp' with rfl|rfl <;> simp [F, forcedX]
  have hrF : r ∉ insert (group i) (insert p (insert (d (m := m) 0 false) F)) := by
    rcases hr' with rfl | ⟨b,rfl⟩ <;> rcases hp' with rfl|rfl <;> simp [F, forcedX]
  have hsub : insert r (insert (group i) (insert p (insert (d (m := m) 0 false) F))) ⊆ S := by
    exact Finset.insert_subset_iff.mpr ⟨hr, Finset.insert_subset_iff.mpr ⟨hq,
      Finset.insert_subset_iff.mpr ⟨hp, Finset.insert_subset_iff.mpr ⟨hD, Finset.union_subset hA hX⟩⟩⟩⟩
  have hc := Finset.card_le_card hsub
  have hAX : Disjoint (as m) (forcedX m) := (disj_ax m).mono_right (Finset.erase_subset _ _)
  rw [Finset.card_insert_of_notMem hrF, Finset.card_insert_of_notMem hqF,
      Finset.card_insert_of_notMem hpF, Finset.card_insert_of_notMem hdF] at hc
  unfold F at hc
  rw [Finset.card_union_of_disjoint hAX, card_as, card_forcedX] at hc
  omega

theorem exact_total_domination (m : ℕ) :
    (∃ S : Finset (V m), total S ∧ S.card = 4*(m+2)+3) ∧
    ∀ S : Finset (V m), total S → 4*(m+2)+3 ≤ S.card :=
  ⟨⟨solution m, solution_total m, solution_card m⟩, total_lower⟩

theorem rep_connected (v : V m) (hv : v ∈ nearSet m) :
    (H m).Reachable ⟨v,hv⟩ ⟨rep v, reps_subset _ (rep_reps v hv)⟩ := by
  let va : nearSet m := ⟨a 0 false, (mem_nearSet _).2 trivial⟩
  let vx : nearSet m := ⟨x 0 false, (mem_nearSet _).2 ⟨rfl,rfl⟩⟩
  let vd : nearSet m := ⟨d 0 false, (mem_nearSet _).2 trivial⟩
  let vt : nearSet m := ⟨tail, (mem_nearSet _).2 trivial⟩
  have hx : (H m).Reachable vx va := by
    apply Adj.reachable
    change (G m).Adj (x 0 false) (a 0 false)
    simp
  have hd : (H m).Reachable vd va := by
    refine Reachable.trans ?_ hx
    apply Adj.reachable
    change (G m).Adj (d 0 false) (x 0 false)
    simp
  have ht : (H m).Reachable vt va := by
    refine Reachable.trans ?_ hd
    apply Adj.reachable
    change (G m).Adj tail (d 0 false)
    simp
  have hv' := (mem_nearSet v).1 hv
  cases v with
  | tail => exact ht
  | group i => exact .rfl
  | a i b => exact .rfl
  | d i b =>
    by_cases h : special i b
    · obtain ⟨rfl,rfl⟩ := h
      simpa [rep,special,va,vd] using hd
    · simp [rep,h]
  | x i b =>
    obtain ⟨rfl,rfl⟩ := hv'
    simpa [rep,special,va,vx] using hx
  | hub => exact hv'.elim
  | leaf i b => exact hv'.elim
  | u i b => exact hv'.elim

theorem exact_components (m : ℕ) : Nat.card (H m).ConnectedComponent = 5*(m+2)-1 := by
  apply le_antisymm _ (components_lower m)
  have hs : Function.Surjective (fun v : reps m =>
      (H m).connectedComponentMk ⟨v.val,reps_subset _ v.prop⟩) := by
    intro q
    induction q using ConnectedComponent.ind with
    | _ v =>
      refine ⟨⟨rep v.val, rep_reps _ v.prop⟩, ?_⟩
      exact ConnectedComponent.sound (rep_connected _ v.prop).symm
  have h := Nat.card_le_card_of_surjective _ hs
  have hr : Nat.card ↥(reps m) = (reps m).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hr, card_reps] at h
  exact h

theorem exists_total_card (m : ℕ) : ∃ n, ∃ S : Finset (V m), total S ∧ S.card = n :=
  ⟨_, solution m, solution_total m, rfl⟩

noncomputable def totalDominationNumber (m : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_total_card m)

theorem totalDominationNumber_eq (m : ℕ) : totalDominationNumber m = 4*(m+2)+3 := by
  classical
  unfold totalDominationNumber
  obtain ⟨S,hS,he⟩ := Nat.find_spec (exists_total_card m)
  exact le_antisymm (Nat.find_min' (exists_total_card m)
    ⟨solution m,solution_total m,solution_card m⟩) (he ▸ total_lower S hS)

theorem unbounded_exact (K : ℕ) :
    ∃ m, totalDominationNumber m + K < Nat.card (H m).ConnectedComponent := by
  refine ⟨K+3,?_⟩
  rw [totalDominationNumber_eq, exact_components]
  omega


end Wowii354Family
#print axioms Wowii354Family.exact_components
#print axioms Wowii354Family.exact_total_domination
#print axioms Wowii354Family.totalDominationNumber_eq
