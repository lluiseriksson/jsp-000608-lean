/-
Copyright 2026 Lluis Eriksson. Original proof licensed under the MIT license.
The two definitions and final theorem statement identified in NOTICE are
from the Formal Conjectures Authors, licensed under Apache 2.0. This file
supplies a new graph construction and proof in place of the open proof body.
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Order.Zorn

/-!
# Erdős 740 (JSP-000608)

Inspired by Johan Land's predecessor coloring. Here vertices are relations,
and a maximal partial function replaces the transfinite sequence argument.
-/

open scoped Cardinal

namespace SimpleGraph

noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

end SimpleGraph

namespace Erdos740

def NoShortOddCycle {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → Odd c.length → c.length > r

open SimpleGraph

universe u

/-- A vertex is a relation from labels to sets of labels. Only partial
functions can be the target of an arrow. -/
abbrev Vertex (L : Type u) := Set (L × Set L)

variable {L : Type u}

/-- The domain of the relation. -/
def keys (A : Vertex L) : Set L := Prod.fst '' A

/-- The arrow records the domain of its source at a fresh label in the target. -/
def Step (A B : Vertex L) (i : L) : Prop :=
  Set.InjOn Prod.fst B ∧ A ⊆ B ∧ i ∉ keys A ∧ (i, keys A) ∈ B

lemma Step.irrefl {A : Vertex L} {i : L} (h : Step A A i) : False :=
  h.2.2.1 (Set.mem_image_of_mem Prod.fst h.2.2.2)

/-- Forget the direction and label of each arrow. -/
def host (L : Type u) : SimpleGraph (Vertex L) where
  Adj A B := (∃ i, Step A B i) ∨ (∃ i, Step B A i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    rintro A (⟨i, h⟩ | ⟨i, h⟩)
    · exact h.irrefl
    · exact h.irrefl⟩

/-! ## The host needs more colors than there are labels. -/

/-- Each record has a witnessing subrelation of the indicated color and domain.
The witness remains valid when the relation grows as a partial function. -/
def Good (f : Vertex L → L) (A : Vertex L) : Prop :=
  Set.InjOn Prod.fst A ∧
  ∀ p ∈ A, ∃ B : Vertex L, B ⊆ A ∧ f B ∉ keys B ∧ (f B, keys B) = p

lemma good_sUnion (f : Vertex L → L) (c : Set (Vertex L))
    (hc : c ⊆ {A | Good f A}) (chain : IsChain (· ⊆ ·) c) : Good f (⋃₀ c) := by
  constructor
  · intro p hp q hq he
    obtain ⟨A, hA, hpA⟩ := Set.mem_sUnion.mp hp
    obtain ⟨B, hB, hqB⟩ := Set.mem_sUnion.mp hq
    rcases chain.total hA hB with hab | hba
    · exact (hc hB).1 (hab hpA) hqB he
    · exact (hc hA).1 hpA (hba hqB) he
  · intro p hp
    obtain ⟨A, hA, hpA⟩ := Set.mem_sUnion.mp hp
    obtain ⟨B, hBA, hf, he⟩ := (hc hA).2 p hpA
    exact ⟨B, hBA.trans (Set.subset_sUnion_of_mem hA), hf, he⟩

/-- A proper labeling would let us extend a maximal good relation by one record. -/
theorem no_labeling (f : Vertex L → L)
    (proper : ∀ ⦃A B⦄, (host L).Adj A B → f A ≠ f B) : False := by
  obtain ⟨A, hA, hmax⟩ := zorn_subset {A | Good f A} fun c hc chain =>
    ⟨⋃₀ c, good_sUnion f c hc chain, fun _ hs => Set.subset_sUnion_of_mem hs⟩
  have fresh : f A ∉ keys A := by
    rintro ⟨p, hp, he⟩
    obtain ⟨B, hBA, hf, rfl⟩ := hA.2 p hp
    exact proper (A := B) (B := A) (.inl ⟨f B, hA.1, hBA, hf, hp⟩) he
  let p := (f A, keys A)
  have missing : p ∉ A := fun h => fresh (Set.mem_image_of_mem Prod.fst h)
  have larger : Good f (insert p A) := by
    refine ⟨(Set.injOn_insert missing).mpr ⟨hA.1, fresh⟩, ?_⟩
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨A, Set.subset_insert _ _, fresh, rfl⟩
    · obtain ⟨B, hBA, hf, he⟩ := hA.2 q hq
      exact ⟨B, hBA.trans (Set.subset_insert _ _), hf, he⟩
  exact missing (hmax larger (Set.subset_insert _ _) (Set.mem_insert _ _))

theorem host_lower (L : Type u) : Cardinal.mk L < (host L).chromaticCardinal := by
  have hne : {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ),
      Nonempty ((host L).Coloring C)}.Nonempty :=
    ⟨_, Vertex L, rfl, ⟨Coloring.mk id fun h => h.ne⟩⟩
  obtain ⟨C, hC, ⟨c⟩⟩ := csInf_mem hne
  by_contra! h
  have hle : Cardinal.mk C ≤ Cardinal.mk L := hC ▸ h
  obtain ⟨e⟩ := hle
  exact no_labeling (fun A => e (c A)) fun _ _ hadj he => c.valid hadj (e.injective he)

/-! ## Triangle-free subgraphs can be colored by labels plus one extra color. -/

/-- The same label used on two incoming arrows along a chain identifies
the same predecessor. Both sources sit in the larger partial function. -/
lemma common_source {P Q A B : Vertex L} {i : L}
    (hP : Step P A i) (hQ : Step Q B i) (hAB : A ⊆ B) : P = Q := by
  have he : (i, keys P) = (i, keys Q) :=
    hQ.1 (hAB hP.2.2.2) hQ.2.2.2 rfl
  exact (hQ.1.image_eq_image_iff (hP.2.1.trans hAB) hQ.2.1).mp (congrArg Prod.snd he)

lemma triangle_forbidden {V : Type u} {G : SimpleGraph V} (h : NoShortOddCycle G 3)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  let w : G.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
  have hw : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    simp [w, Walk.isPath_def, hyz.ne, hzx.ne, hxy.ne.symm]
  exact (lt_irrefl 3) (h x w hw ⟨1, rfl⟩)

variable (H : (host L).Subgraph)

/-- An incoming edge must actually be present in the chosen subgraph. -/
def Incoming (A : H.verts) (i : L) : Prop :=
  ∃ P : H.verts, H.coe.Adj P A ∧ Step P.val A.val i

/-- Use any available incoming label, with a separate color for sources. -/
lemma pick_color (A : H.verts) :
    ∃ d : Option L, (∀ i, Incoming H A i → d ≠ none) ∧
      ∀ i, d = some i → Incoming H A i := by
  by_cases h : ∃ i, Incoming H A i
  · obtain ⟨i, hi⟩ := h
    refine ⟨some i, fun _ _ => Option.some_ne_none _, ?_⟩
    rintro j he
    exact Option.some.inj he ▸ hi
  · exact ⟨none, fun i hi => (h ⟨i, hi⟩).elim, fun _ he => nomatch he⟩

theorem subgraph_upper (h : NoShortOddCycle H.coe 3) :
    H.coe.chromaticCardinal ≤ Cardinal.mk (Option L) := by
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice (pick_color H)
  have different (A B : H.verts) (hab : H.coe.Adj A B)
      (step : ∃ i, Step A.val B.val i) : d A ≠ d B := by
    obtain ⟨i, hi⟩ := step
    have nonempty := (hd B).1 i ⟨A, hab, hi⟩
    intro he
    cases hb : d B with
    | none => exact nonempty hb
    | some j =>
      obtain ⟨P, hp, sp⟩ := (hd A).2 j (he.trans hb)
      obtain ⟨Q, hq, sq⟩ := (hd B).2 j hb
      have hpq : P = Q := Subtype.ext (common_source sp sq hi.2.1)
      subst Q
      exact triangle_forbidden h hp hab hq.symm
  have coloring : H.coe.Coloring (Option L) := by
    refine Coloring.mk d ?_
    intro A B hab
    rcases H.coe_adj_sub A B hab with hAB | hBA
    · exact different A B hab hAB
    · exact (different B A hab.symm hBA).symm
  exact csInf_le (OrderBot.bddBelow _) ⟨Option L, rfl, ⟨coloring⟩⟩

/-- The gap at the countable cardinal, in an arbitrary universe. -/
theorem obstruction :
    ∃ (V : Type u) (G : SimpleGraph V), ℵ₀ < G.chromaticCardinal ∧
      ∀ H : G.Subgraph, NoShortOddCycle H.coe 3 → H.coe.chromaticCardinal ≤ ℵ₀ := by
  refine ⟨_, host (ULift.{u} ℕ), ?_, fun H h => (subgraph_upper H h).trans Cardinal.mk_le_aleph0⟩
  simpa using host_lower (ULift.{u} ℕ)

/-- JSP-000608

Can short-odd-cycle structures be removed from a graph of infinite chromatic number while preserving its chromatic number?

No. The obstruction already applies at cutoff three. -/
theorem erdos_740 :
    ¬ ∀ (V : Type*) (G : SimpleGraph V),
      ℵ₀ ≤ G.chromaticCardinal →
        ∀ (r : ℕ),
          ∃ (H : G.Subgraph), H.coe.chromaticCardinal = G.chromaticCardinal ∧
            NoShortOddCycle H.coe r := by
  intro preserve
  obtain ⟨V, G, hG, bound⟩ := obstruction
  obtain ⟨H, eq, hH⟩ := preserve V G hG.le 3
  exact hG.not_ge (eq ▸ bound H hH)

end Erdos740
