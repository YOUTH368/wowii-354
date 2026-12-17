/- SPDX-License-Identifier: MIT -/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation

namespace Wowii354
open SimpleGraph
abbrev V := Fin 57

def par (v : Nat) : Nat :=
  if v ≤ 5 then 0 else if v = 56 then 9 else
  match (v - 6) % 5 with
  | 0 => 1 + (v - 6) / 10
  | 1 => v - 1
  | 2 => v - 1
  | 3 => v - 1
  | _ => v - 3

def G : SimpleGraph V where
  Adj a b := a ≠ b ∧ (par a.val = b.val ∨ par b.val = a.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (par a.val = b.val ∨ par b.val = a.val)))

end Wowii354

namespace Wowii354
open SimpleGraph
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def D : Finset V := {0,1,7,8,9,12,13,17,18,22,23,27,28,32,33,37,38,42,43,47,48,52,53}
def neighbors (v : V) : Finset V := Finset.univ.filter (G.Adj v)

theorem totalDom_cert : ∀ v : V, ∃ u ∈ D, G.Adj v u := by decide +kernel
theorem D_card : D.card = 23 := by decide +kernel

def N2 : Finset V := Finset.univ.filter fun v => (neighbors v).card = 2
def N : Finset V := Finset.univ.filter fun v => (∃ u : V, u ∈ N2 ∧ G.Adj v u)
def H := G.induce (N : Set V)

theorem N_exact (v : V) : v ∈ N ↔ ∃ u : V, G.degree u = 2 ∧ G.Adj u v := by
  have hd (u : V) : (neighbors u).card = G.degree u := by
    simp [neighbors, SimpleGraph.neighborFinset_eq_filter, SimpleGraph.degree]
  simp only [N, N2, Finset.mem_filter, Finset.mem_univ, true_and, hd]
  exact exists_congr fun u => and_congr_right fun _ => G.adj_comm v u


def reps : Finset V := {1,2,3,4,5,7,12,14,17,19,22,24,27,29,32,34,37,39,42,44,47,49,52,54}
def label (v : V) : V := if v = 8 ∨ v = 9 ∨ v = 56 then 7 else v

theorem reps_in_N : ∀ v ∈ reps, v ∈ N := by decide +kernel
theorem reps_fixed : ∀ v ∈ reps, label v = v := by decide +kernel
theorem label_cert : ∀ v w : V, v ∈ N → w ∈ N → G.Adj v w → label v = label w := by
  decide +kernel

def componentLabel : H.ConnectedComponent → V :=
  Quot.lift (fun v : (N : Set V) => label v.val) (by
    intro u v h
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | @cons a b c hab p ih => exact (label_cert a.val b.val a.prop b.prop hab).trans ih)

theorem components_bound : 24 ≤ Nat.card H.ConnectedComponent := by
  have hin : Function.Injective (fun v : reps =>
      H.connectedComponentMk ⟨v.val, reps_in_N v.val v.prop⟩) := by
    intro u v he
    have h := congrArg componentLabel he
    change label u.val = label v.val at h
    rw [reps_fixed u.val u.prop, reps_fixed v.val v.prop] at h
    exact Subtype.ext h
  have hh := Nat.card_le_card_of_injective _ hin
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hh
  exact (show 24 = reps.card by decide +kernel) ▸ hh

theorem par_lt : ∀ v : V, v ≠ 0 → par v.val < v.val := by decide +kernel

theorem reaches_root (v : V) : G.Reachable v 0 := by
  generalize hm : v.val = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    by_cases hv : v = 0
    · subst v
      exact .rfl
    · have hp := par_lt v hv
      let u : V := ⟨par v.val, hp.trans v.isLt⟩
      have e : G.Adj v u := ⟨fun he => (show ¬ v.val = par v.val by omega) (congrArg Fin.val he), Or.inl rfl⟩
      exact e.reachable.trans (ih u.val (hm ▸ hp) u rfl)

theorem connected : G.Connected := by
  constructor
  intro v w
  exact (reaches_root v).trans (reaches_root w).symm

theorem edge_count : G.edgeFinset.card = 56 := by decide +kernel

theorem tree : G.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have he : Fintype.card G.edgeSet = G.edgeFinset.card := by
    simpa using Fintype.card_coe G.edgeFinset
  rw [he]
  rw [edge_count]
  rfl

end Wowii354
#print axioms Wowii354.tree
#print axioms Wowii354.totalDom_cert
#print axioms Wowii354.D_card
#print axioms Wowii354.N_exact
#print axioms Wowii354.components_bound

namespace Wowii354

open SimpleGraph

set_option maxHeartbeats 0
set_option maxRecDepth 10000

-- Upper-bound certificate: each nonroot vertex has a predecessor one step closer.
private theorem edistUpper (r : V) (f : V → Nat) (hz : f r = 0)
    (prev : V → V) (hp : ∀ v, v ≠ r → G.Adj (prev v) v ∧ f (prev v) + 1 = f v) (v : V) :
    G.edist r v ≤ (f v : ℕ∞) := by
  have step : ∀ n : Nat, ∀ v, f v = n → G.edist r v ≤ (f v : ℕ∞) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hn
      by_cases hvr : v = r
      · subst v
        simp [hz]
      · obtain ⟨ha, hd⟩ := hp v hvr
        have hlt : f (prev v) < n := by omega
        have hstep := G.edist_triangle (u := r) (v := prev v) (w := v)
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha] at hstep
        apply hstep.trans
        calc
          G.edist r (prev v) + 1 ≤ (f (prev v) : ℕ∞) + 1 :=
            add_le_add (ih (f (prev v)) hlt (prev v) rfl) (le_refl (1 : ℕ∞))
          _ = (f v : ℕ∞) := by exact_mod_cast hd
  exact step (f v) v rfl

-- Lower-bound certificate: the labels cannot increase by more than one per edge.
private theorem edistLower (r : V) (f : V → Nat) (hz : f r = 0)
    (hl : ∀ {a b}, G.Adj a b → f b ≤ f a + 1) (v : V) :
    (f v : ℕ∞) ≤ G.edist r v := by
  have along : ∀ {a b} (p : G.Walk a b), f b ≤ f a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a c b ea q ih =>
      have hh := hl ea
      simp only [Walk.length_cons]
      omega
  rw [SimpleGraph.edist]
  apply le_iInf
  intro p
  exact_mod_cast (show f v ≤ p.length by simpa [hz] using along p)

private def parentV (a : V) : V := Fin.ofNat 57 (par a.val)

private theorem parent_of_eq {a b : V} (h : par a.val = b.val) : parentV a = b := by
  apply Fin.ext
  simp [parentV, h]

private theorem lipschitz_of_parent (f : V → Nat)
    (hc : ∀ a, f a ≤ f (parentV a) + 1 ∧ f (parentV a) ≤ f a + 1)
    {a b : V} (h : G.Adj a b) : f b ≤ f a + 1 := by
  change a ≠ b ∧ (par a.val = b.val ∨ par b.val = a.val) at h
  rcases h.2 with h | h
  · simpa [parent_of_eq h] using (hc a).2
  · simpa [parent_of_eq h] using (hc b).1

-- Separation certificates for endpoints 56 and 19; predecessor certificates for
-- upper bounds at vertices 0 and 1. Every finite check below uses kernel reduction.
private def dist0 : V → Nat := ![0, 1, 1, 1, 1, 1, 2, 3, 4, 5, 4, 2, 3, 4, 5, 4, 2, 3, 4, 5, 4, 2, 3, 4, 5, 4, 2, 3, 4, 5, 4, 2, 3, 4, 5, 4, 2, 3, 4, 5, 4, 2, 3, 4, 5, 4, 2, 3, 4, 5, 4, 2, 3, 4, 5, 4, 6]
private def prev0 : V → V := ![0, 0, 0, 0, 0, 0, 1, 6, 7, 8, 7, 1, 11, 12, 13, 12, 2, 16, 17, 18, 17, 2, 21, 22, 23, 22, 3, 26, 27, 28, 27, 3, 31, 32, 33, 32, 4, 36, 37, 38, 37, 4, 41, 42, 43, 42, 5, 46, 47, 48, 47, 5, 51, 52, 53, 52, 9]
private def dist1 : V → Nat := ![1, 0, 2, 2, 2, 2, 1, 2, 3, 4, 3, 1, 2, 3, 4, 3, 3, 4, 5, 6, 5, 3, 4, 5, 6, 5, 3, 4, 5, 6, 5, 3, 4, 5, 6, 5, 3, 4, 5, 6, 5, 3, 4, 5, 6, 5, 3, 4, 5, 6, 5, 3, 4, 5, 6, 5, 5]
private def prev1 : V → V := ![1, 1, 0, 0, 0, 0, 1, 6, 7, 8, 7, 1, 11, 12, 13, 12, 2, 16, 17, 18, 17, 2, 21, 22, 23, 22, 3, 26, 27, 28, 27, 3, 31, 32, 33, 32, 4, 36, 37, 38, 37, 4, 41, 42, 43, 42, 5, 46, 47, 48, 47, 5, 51, 52, 53, 52, 9]
private def dist56 : V → Nat := ![6, 5, 7, 7, 7, 7, 4, 3, 2, 1, 4, 6, 7, 8, 9, 8, 8, 9, 10, 11, 10, 8, 9, 10, 11, 10, 8, 9, 10, 11, 10, 8, 9, 10, 11, 10, 8, 9, 10, 11, 10, 8, 9, 10, 11, 10, 8, 9, 10, 11, 10, 8, 9, 10, 11, 10, 0]
private def dist19 : V → Nat := ![5, 6, 4, 6, 6, 6, 7, 8, 9, 10, 9, 7, 8, 9, 10, 9, 3, 2, 1, 0, 3, 5, 6, 7, 8, 7, 7, 8, 9, 10, 9, 7, 8, 9, 10, 9, 7, 8, 9, 10, 9, 7, 8, 9, 10, 9, 7, 8, 9, 10, 9, 7, 8, 9, 10, 9, 11]

private theorem checkPrev0 : ∀ v, v ≠ 0 → G.Adj (prev0 v) v ∧ dist0 (prev0 v) + 1 = dist0 v := by
  decide +kernel

private theorem checkPrev1 : ∀ v, v ≠ 1 → G.Adj (prev1 v) v ∧ dist1 (prev1 v) + 1 = dist1 v := by
  decide +kernel

private theorem bounds0 : ∀ v, dist0 v ≤ 6 := by decide +kernel
private theorem bounds1 : ∀ v, dist1 v ≤ 6 := by decide +kernel

private theorem lip56 : ∀ v,
    dist56 v ≤ dist56 (parentV v) + 1 ∧ dist56 (parentV v) ≤ dist56 v + 1 := by
  decide +kernel
private theorem lip19 : ∀ v,
    dist19 v ≤ dist19 (parentV v) + 1 ∧ dist19 (parentV v) ≤ dist19 v + 1 := by
  decide +kernel

private theorem farOther : ∀ v : V, v ≠ 0 → v ≠ 1 → 7 ≤ dist56 v ∨ 7 ≤ dist19 v := by
  decide +kernel

private theorem ec0le : G.eccent 0 ≤ 6 := by
  rw [SimpleGraph.eccent_le_iff]
  intro v
  exact (edistUpper 0 dist0 (by decide) prev0 checkPrev0 v).trans (by exact_mod_cast bounds0 v)

private theorem ec1le : G.eccent 1 ≤ 6 := by
  rw [SimpleGraph.eccent_le_iff]
  intro v
  exact (edistUpper 1 dist1 (by decide) prev1 checkPrev1 v).trans (by exact_mod_cast bounds1 v)

private theorem lower56 (v : V) : (dist56 v : ℕ∞) ≤ G.eccent v := by
  exact (edistLower 56 dist56 (by decide) (lipschitz_of_parent dist56 lip56) v).trans
    (G.edist_comm ▸ SimpleGraph.edist_le_eccent (G := G) (u := v) (v := 56))

private theorem lower19 (v : V) : (dist19 v : ℕ∞) ≤ G.eccent v := by
  exact (edistLower 19 dist19 (by decide) (lipschitz_of_parent dist19 lip19) v).trans
    (G.edist_comm ▸ SimpleGraph.edist_le_eccent (G := G) (u := v) (v := 19))

private theorem farOtherEc (v : V) (hn0 : v ≠ 0) (hn1 : v ≠ 1) : (7 : ℕ∞) ≤ G.eccent v := by
  rcases farOther v hn0 hn1 with h | h
  · exact (by exact_mod_cast h : (7 : ℕ∞) ≤ (dist56 v : ℕ∞)).trans (lower56 v)
  · exact (by exact_mod_cast h : (7 : ℕ∞) ≤ (dist19 v : ℕ∞)).trans (lower19 v)

private theorem min6 (v : V) : (6 : ℕ∞) ≤ G.eccent v := by
  by_cases h0 : v = 0
  · subst v
    exact lower56 0
  by_cases h1 : v = 1
  · subst v
    exact lower19 1
  exact (by decide : (6 : ℕ∞) ≤ 7).trans (farOtherEc v h0 h1)

theorem radius_eq_six : G.radius = 6 := by
  exact le_antisymm (SimpleGraph.radius_le_eccent.trans ec0le) (le_iInf min6)

theorem center_eq_pair : G.center = ({0, 1} : Set V) := by
  ext v
  rw [SimpleGraph.mem_center_iff, radius_eq_six]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    by_contra! hn
    have h := farOtherEc v hn.1 hn.2
    rw [hv] at h
    exact (by decide : ¬ ((7 : ℕ∞) ≤ 6)) h
  · rintro (rfl | rfl)
    · exact le_antisymm ec0le (min6 0)
    · exact le_antisymm ec1le (min6 1)

theorem center_ncard : G.center.ncard = 2 := by
  rw [center_eq_pair]
  exact Set.ncard_pair (by decide : (0 : V) ≠ 1)

end Wowii354

namespace Wowii354

/-- The concrete 57-vertex tree refutes WOWII #354. The strict inequality is
the negation of the conjectured bound after multiplication by two; the
minimum size of a total dominating set is no larger than this witness. -/
theorem counterexample :
    G.IsTree ∧ 2 < Fintype.card V ∧
      ∃ d : Finset V, (∀ v : V, ∃ u ∈ d, G.Adj v u) ∧
        2 * d.card <
          G.center.ncard * Nat.card
            (G.induce {v : V | ∃ u : V, G.degree u = 2 ∧ G.Adj u v}).ConnectedComponent := by
  refine ⟨tree, by decide, D, totalDom_cert, ?_⟩
  have hn : (N : Set V) = {v : V | ∃ u : V, G.degree u = 2 ∧ G.Adj u v} := by
    ext v
    exact N_exact v
  rw [← hn, center_ncard, D_card]
  have hb := components_bound
  change 24 ≤ Nat.card (G.induce (N : Set V)).ConnectedComponent at hb
  omega

end Wowii354

#print axioms Wowii354.counterexample

namespace Wowii354
open SimpleGraph

set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- These 23 test vertices have disjoint open neighborhoods. The list consists
-- of the 20 terminal leaves, the extended arm's d, the hub and its first group.
private def lowerTests : Finset V := {0, 1, 9, 10, 14, 15, 19, 20, 24, 25, 29, 30, 34, 35, 39, 40, 44, 45, 49, 50, 54, 55, 56}
private def lowerTestOf : V → V := ![1, 0, 0, 0, 0, 0, 1, 10, 9, 56, 0, 1, 15, 14, 0, 0, 0, 20, 19, 0, 0, 0, 25, 24, 0, 0, 0, 30, 29, 0, 0, 0, 35, 34, 0, 0, 0, 40, 39, 0, 0, 0, 45, 44, 0, 0, 0, 50, 49, 0, 0, 0, 55, 54, 0, 0, 9]

private theorem lowerTests_card : lowerTests.card = 23 := by decide +kernel
private theorem lowerTestOf_cert : ∀ t v : V, t ∈ lowerTests → G.Adj t v → lowerTestOf v = t := by
  decide +kernel

/-- Every total dominating set of this same 57-vertex graph has at least 23
vertices. This uses a disjoint-neighborhood certificate, not enumeration of sets. -/
theorem totalDom_lower (d : Finset V) (hd : ∀ v : V, ∃ u ∈ d, G.Adj v u) : 23 ≤ d.card := by
  classical
  choose f hf hadj using hd
  let φ : lowerTests → d := fun t => ⟨f t.val, hf t.val⟩
  have hφ : Function.Injective φ := by
    intro t u h
    have he : f t.val = f u.val := congrArg Subtype.val h
    apply Subtype.ext
    calc
      t.val = lowerTestOf (f t.val) := (lowerTestOf_cert t.val _ t.prop (hadj t.val)).symm
      _ = lowerTestOf (f u.val) := congrArg lowerTestOf he
      _ = u.val := lowerTestOf_cert u.val _ u.prop (hadj u.val)
  have hb := Nat.card_le_card_of_injective φ hφ
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, lowerTests_card] using hb

/-- The witness realizes the exact total domination number, expressed without
imposing any auxiliary definition of minimum on graphs without such a set. -/
theorem totalDom_exact :
    (∃ d : Finset V, d.card = 23 ∧ ∀ v : V, ∃ u ∈ d, G.Adj v u) ∧
      (∀ d : Finset V, (∀ v : V, ∃ u ∈ d, G.Adj v u) → 23 ≤ d.card) :=
  ⟨⟨D, D_card, totalDom_cert⟩, totalDom_lower⟩

/-- The minimum of the realized total dominating set sizes. -/
noncomputable def totalDominationNumber : ℕ :=
  sInf { n : ℕ | ∃ d : Finset V, d.card = n ∧ ∀ v : V, ∃ u ∈ d, G.Adj v u }

/-- The concrete graph has total domination number exactly 23. -/
theorem totalDominationNumber_eq : totalDominationNumber = 23 := by
  let S : Set ℕ := { n | ∃ d : Finset V, d.card = n ∧ ∀ v : V, ∃ u ∈ d, G.Adj v u }
  have h23 : 23 ∈ S := totalDom_exact.1
  change sInf S = 23
  apply le_antisymm (Nat.sInf_le h23)
  obtain ⟨d, hcard, hdom⟩ := Nat.sInf_mem (show S.Nonempty from ⟨23, h23⟩)
  exact hcard ▸ totalDom_lower d hdom

private def componentStep (v : V) : V :=
  if v = 8 then 7 else if v = 9 then 8 else if v = 56 then 9 else v

private theorem componentStep_mem : ∀ v : V, v ∈ N → componentStep v ∈ N := by
  decide +kernel

private theorem componentStep_edge :
    ∀ v : V, v ∈ N → componentStep v = v ∨ G.Adj v (componentStep v) := by
  decide +kernel

private theorem componentStep_final :
    ∀ v : V, v ∈ N → componentStep (componentStep (componentStep v)) = label v := by
  decide +kernel

private theorem label_mem_reps : ∀ v : V, v ∈ N → label v ∈ reps := by
  decide +kernel

private def componentStepH (v : (N : Set V)) : (N : Set V) :=
  ⟨componentStep v.val, componentStep_mem v.val v.prop⟩

private theorem componentStepH_reachable (v : (N : Set V)) :
    H.Reachable v (componentStepH v) := by
  rcases componentStep_edge v.val v.prop with h | h
  · have he : componentStepH v = v := Subtype.ext h
    rw [he]
  · exact (show H.Adj v (componentStepH v) from h).reachable

private theorem reps_surj :
    Function.Surjective (fun v : reps =>
      H.connectedComponentMk ⟨v.val, reps_in_N v.val v.prop⟩) := by
  intro c
  refine SimpleGraph.ConnectedComponent.ind ?_ c
  intro v
  let w : reps := ⟨label v.val, label_mem_reps v.val v.prop⟩
  refine ⟨w, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
  have h := (componentStepH_reachable v).trans
    ((componentStepH_reachable (componentStepH v)).trans
      (componentStepH_reachable (componentStepH (componentStepH v))))
  have he : componentStepH (componentStepH (componentStepH v)) =
      (⟨w.val, reps_in_N w.val w.prop⟩ : (N : Set V)) :=
    Subtype.ext (componentStep_final v.val v.prop)
  rw [he] at h
  exact h.symm

/-- The open-neighborhood induced subgraph has exactly 24 components. -/
theorem components_exact : Nat.card H.ConnectedComponent = 24 := by
  apply le_antisymm _ components_bound
  have h := Nat.card_le_card_of_surjective _ reps_surj
  have hc : reps.card = 24 := by decide +kernel
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, hc] using h

/-- In the direct open-neighborhood formulation of #354, the two exact quantities
are 23 (total domination) and 24 (neighborhood components); there are two centers. -/
theorem counterexample_exact :
    G.IsTree ∧ 2 < Fintype.card V ∧ G.center.ncard = 2 ∧
      Nat.card (G.induce {v : V | ∃ u : V, G.degree u = 2 ∧ G.Adj u v}).ConnectedComponent = 24 ∧
      (∃ d : Finset V, d.card = 23 ∧ ∀ v : V, ∃ u ∈ d, G.Adj v u) ∧
      (∀ d : Finset V, (∀ v : V, ∃ u ∈ d, G.Adj v u) → 23 ≤ d.card) := by
  have hn : (N : Set V) = {v : V | ∃ u : V, G.degree u = 2 ∧ G.Adj u v} := by
    ext v
    exact N_exact v
  exact ⟨tree, by decide, center_ncard, hn ▸ components_exact, totalDom_exact⟩

end Wowii354

#print axioms Wowii354.totalDom_exact
#print axioms Wowii354.totalDominationNumber_eq
#print axioms Wowii354.components_exact
#print axioms Wowii354.counterexample_exact
