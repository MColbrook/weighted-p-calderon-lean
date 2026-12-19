module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Topological completion of a regular-region match

The final paragraph of the proof of Theorem 6.1 in the supplied manuscript
(source lines 2583--2596) uses continuity, noncriticality, and connectedness
to show that the matched regular component fills the domain. The functions
below can be instantiated with the actual gradients once the analytic
matching argument has been proved. They do not assume or assert the inverse
PDE theorem. Mathlib's closed-equalizer and connected-component proofs are
reused with their original attribution and Apache-2.0 licence.
-/

@[expose] public section

namespace WeightedCalderon.Continuation

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Equality of two continuous fields on a region extends to its closure. -/
theorem match_on_closure (a b : X → Y) (ha : Continuous a) (hb : Continuous b)
    (C : Set X) (hmatch : EqOn a b C) : EqOn a b (closure C) := by
  have hclosed : IsClosed {x | a x = b x} := isClosed_eq ha hb
  exact closure_minimal hmatch hclosed

/-- A nonempty open matching region with critical frontier fills a connected
ambient space if the first field never vanishes. The ambient space may be
the domain subtype, so its frontier is precisely the relative frontier. -/
theorem match_region_fills [PreconnectedSpace X] [Zero Y]
    (a b : X → Y) (ha : Continuous a) (hb : Continuous b)
    (C : Set X) (hopen : IsOpen C) (hne : C.Nonempty)
    (ha0 : ∀ x, a x ≠ 0) (hmatch : EqOn a b C)
    (hcritical : ∀ x ∈ frontier C, b x = 0) : C = univ := by
  have hmatchcl := match_on_closure a b ha hb C hmatch
  have hclsub : closure C ⊆ C := by
    intro x hx
    by_contra hnot
    have hfront : x ∈ frontier C := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hx, hnot⟩
    exact ha0 x ((hmatchcl hx).trans (hcritical x hfront))
  have hclosure : closure C = C := subset_antisymm hclsub subset_closure
  have hclosed : IsClosed C := by
    rw [← hclosure]
    exact isClosed_closure
  exact (show IsClopen C from ⟨hclosed, hopen⟩).eq_univ hne

/-- A connected component is relatively closed in its defining set. The
argument uses maximal preconnectedness and derives this property directly. -/
theorem component_closure_inter_subset (S : Set X) (x₀ : X) (hx₀ : x₀ ∈ S) :
    closure (connectedComponentIn S x₀) ∩ S ⊆ connectedComponentIn S x₀ := by
  intro x hx
  have hconn : IsPreconnected (insert x (connectedComponentIn S x₀)) :=
    isPreconnected_connectedComponentIn.subset_closure
      (subset_insert x _) (insert_subset hx.1 subset_closure)
  have hseed : x₀ ∈ insert x (connectedComponentIn S x₀) :=
    mem_insert_of_mem _ (mem_connectedComponentIn hx₀)
  have hsub : insert x (connectedComponentIn S x₀) ⊆ S :=
    insert_subset hx.2 (connectedComponentIn_subset S x₀)
  exact hconn.subset_connectedComponentIn hseed hsub (mem_insert x _)

/-- The frontier of a regular component of a continuous field is critical.
Local connectedness ensures that the component is open; no smooth PDE or
unique-continuation assertion is hidden in this topological statement. -/
theorem regular_component_frontier_critical [LocallyConnectedSpace X] [Zero Y]
    (b : X → Y) (hb : Continuous b) (x₀ : X) (hx₀ : b x₀ ≠ 0) :
    ∀ x ∈ frontier (connectedComponentIn {y | b y ≠ 0} x₀), b x = 0 := by
  have hreg : IsOpen {y | b y ≠ 0} :=
    (isClosed_eq hb continuous_const).isOpen_compl
  have hopen : IsOpen (connectedComponentIn {y | b y ≠ 0} x₀) :=
    hreg.connectedComponentIn
  intro x hx
  by_contra hn
  have hfront : x ∈ closure (connectedComponentIn {y | b y ≠ 0} x₀) ∧
      x ∉ connectedComponentIn {y | b y ≠ 0} x₀ := by
    simpa only [frontier, hopen.interior_eq, mem_sdiff] using hx
  exact hfront.2 (component_closure_inter_subset _ x₀ hx₀ ⟨hfront.1, hn⟩)

/-- The regular component on which two continuous fields match fills the
connected domain if the first field is nowhere zero. This supplies the full
topological inference at source lines 2583--2596, with the analytically
obtained equality on that component as an explicit premise. -/
theorem regular_component_fills [PreconnectedSpace X] [LocallyConnectedSpace X] [Zero Y]
    (a b : X → Y) (ha : Continuous a) (hb : Continuous b) (x₀ : X)
    (ha₀ : ∀ x, a x ≠ 0) (hb₀ : b x₀ ≠ 0)
    (hmatch : EqOn a b (connectedComponentIn {y | b y ≠ 0} x₀)) :
    connectedComponentIn {y | b y ≠ 0} x₀ = univ ∧
      (∀ x, a x = b x) ∧ (∀ x, b x ≠ 0) := by
  have hreg : IsOpen {y | b y ≠ 0} :=
    (isClosed_eq hb continuous_const).isOpen_compl
  have hfill := match_region_fills a b ha hb _ hreg.connectedComponentIn
    ⟨x₀, mem_connectedComponentIn hb₀⟩ ha₀ hmatch
    (regular_component_frontier_critical b hb x₀ hb₀)
  have hall : ∀ x, a x = b x := by
    intro x
    apply hmatch
    rw [hfill]
    trivial
  exact ⟨hfill, hall, fun x => (hall x) ▸ ha₀ x⟩

end WeightedCalderon.Continuation
