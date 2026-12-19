module
public import ActualSmoothDomainPrescribedGradientFinitePatches
import Mathlib.Tactic
/-! Pointwise genuine local Holder readings give one Holder reading on an
entire compact closure. The finite open cover and smooth partition are actually
constructed. Every coordinate still reads the SAME original AE field.
No supplied finite atlas, overlap identity or extension field is used.
Attributed compact subcover/partition and preceding finite reading proof reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_holder_reading_on_compact_of_pointwise_local_readings
    {n d : ℕ} (Ω K : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hΩK : Ω⊆K)
    (g : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    {γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hLocal : ∀ P∈K,∃ (r : ℝ) (C : ℝ≥0)
      (G : Fin d → EuclideanSpace ℝ (Fin n) → ℝ),
      0<r ∧
      (∀ i,HolderOnWith C γ (G i) (K∩closedBall P r)) ∧
      ∀ i,G i =ᵐ[volume.restrict (Ω∩ball P r)] g i) :
    ∃ (C : ℝ≥0) (G : Fin d → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i,ContinuousOn (G i) K) ∧ (∀ i,HolderOnWith C γ (G i) K) ∧
      ∀ i,G i =ᵐ[volume.restrict Ω] g i := by
  classical
  have hAt : ∀ P : K,∃ (r : ℝ) (C : ℝ≥0)
      (G : Fin d → EuclideanSpace ℝ (Fin n) → ℝ),
      0<r ∧
      (∀ i,HolderOnWith C γ (G i) (K∩closedBall (P : EuclideanSpace ℝ (Fin n)) r)) ∧
      ∀ i,G i =ᵐ[volume.restrict
        (Ω∩ball (P : EuclideanSpace ℝ (Fin n)) r)] g i :=
    fun P => hLocal P P.property
  choose r C F hr hFH hFAE using hAt
  have hCover : K⊆⋃ P : K,ball (P : EuclideanSpace ℝ (Fin n)) (r P) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover
    (fun P : K => ball (P : EuclideanSpace ℝ (Fin n)) (r P))
    (fun _ => isOpen_ball) hCover
  let U : ↥s → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i => ball (i.val : EuclideanSpace ℝ (Fin n)) (r i.val)
  have hFiniteCover : K⊆⋃ i : ↥s,U i := by
    intro x hx
    obtain ⟨i,his,hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i,his⟩,hxi⟩
  have hOne (j : Fin d) : ∃ (Ch : ℝ≥0) (G : EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn G K ∧ HolderOnWith Ch γ G K ∧ G =ᵐ[volume.restrict Ω] g j := by
    apply exists_actual_holder_reading_of_finite_local_readings Ω K hΩ hK hΩK U
      (fun _ => isOpen_ball) (fun _ => isBounded_ball) hFiniteCover
      (g j) (fun i => F i.val j) (fun i => C i.val) hγ0 hγ1
    · intro i
      exact (hFH i.val j).mono
        (fun x hx => ⟨hx.1,ball_subset_closedBall hx.2⟩)
    · intro i
      exact hFAE i.val j
  choose Ch G hGC hGH hGAE using hOne
  refine ⟨∑ j,Ch j,G,hGC,?_,hGAE⟩
  intro j
  exact (hGH j).mono_const (Finset.single_le_sum (f := Ch)
    (fun k _ => show 0≤Ch k from zero_le) (Finset.mem_univ j))

end WeightedCalderon.CriticalRegularity
