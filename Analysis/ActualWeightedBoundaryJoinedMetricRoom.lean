module
public import ClosedVectorExtension
public import BoundaryJoinedRegular
public import LinearizedConductivityMetric
public import MetricConductivityRecovery
import Mathlib.Tactic

/-! A genuine joined metric room for the preceding weighted forms of Section 4.
No nonlinear scalar, original weak PDE or desired smooth source reader is assumed.
The continuous closed-domain field is extended only as auxiliary vector data.
Actual regular-component smoothness and literal tensor matching glue the original
weighted metric to the selected boundary metric. The entire boundary-joined
regular union is retained; accessibility and the ambient nonzero room are derived.
Codex AI, reusing the attributed Tietze vector extension,
boundary accessibility, linearized metric calculus and inverse-conductivity proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.Accessibility
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_weighted_boundary_joined_metric_room
    {m : ℕ} {p : ℝ} (D Dhat : SmoothBoundedDomain (m+1))
    (hn : 3 ≤ m+1) (hp : 1 < p)
    (hClosure : closure (D.carrier : Set (Space (m+1))) ⊆ Dhat.carrier)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))), a x ≠ 0)
    (haR : ContDiffOn ℝ ∞ a (boundaryJoinedRegular D.carrier a
      (frontier (D.carrier : Set (Space (m+1))))))
    (N : Set (Space (m+1))) (hN : IsOpen N)
    (hΓN : frontier (D.carrier : Set (Space (m+1))) ⊆ N)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (hMatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ N, ∀ i j,
      CalderonN.divergenceCoeff g x i j = LinearizedLocal.coefficient p γ a i j x) :
    ∃ (v : Space (m+1) → Space (m+1)) (T : Set (Space (m+1)))
      (G : CalderonN.MetricField (m+1)),
      Continuous v ∧ EqOn v a (closure (D.carrier : Set (Space (m+1)))) ∧
      IsOpen T ∧ frontier (D.carrier : Set (Space (m+1))) ⊆ T ∧
      boundaryJoinedRegular D.carrier a
        (frontier (D.carrier : Set (Space (m+1)))) ⊆ T ∧
      T ⊆ Dhat.carrier ∧ T ⊆ exteriorAccessible D.carrier a ∧
      T ⊆ N ∪ boundaryJoinedRegular D.carrier a
        (frontier (D.carrier : Set (Space (m+1)))) ∧
      (∀ x ∈ T, v x ≠ 0) ∧
      CalderonN.SmoothMetric T G ∧ EqOn G g N ∧
      EqOn G (linearizedMetric p γ a)
        (boundaryJoinedRegular D.carrier a
          (frontier (D.carrier : Set (Space (m+1))))) ∧
      (∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ T, a x = v x) ∧
      ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ T, ∀ i j,
        CalderonN.divergenceCoeff G x i j = LinearizedLocal.coefficient p γ a i j x := by
  classical
  let R := boundaryJoinedRegular D.carrier a
    (frontier (D.carrier : Set (Space (m+1))))
  have hR : IsOpen R := boundaryJoinedRegular_isOpen D a ha _
  have hRsub : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0} :=
    boundaryJoinedRegular_subset_regular _ _ _
  have hRA : R ⊆ exteriorAccessible D.carrier a :=
    boundaryJoinedRegular_subset_exteriorAccessible D a ha _ (subset_refl _) hne
  obtain ⟨U,hDU,hγU⟩ := hγ.1
  have hγR : ContDiffOn ℝ ∞ γ R :=
    hγU.mono (fun x hx => hDU (subset_closure (hRsub hx).1))
  have hPos : ∀ x ∈ R, 0 < γ x :=
    fun x hx => hγ.2 x (subset_closure (hRsub hx).1)
  have hNon : ∀ x ∈ R, a x ≠ 0 := fun x hx => (hRsub hx).2
  have hMetric : CalderonN.SmoothMetric R (linearizedMetric p γ a) :=
    smoothMetric_linearized hR p hp γ a hγR haR hPos hNon
  have hTensor : ∀ x ∈ R, ∀ i j,
      CalderonN.divergenceCoeff (linearizedMetric p γ a) x i j =
        LinearizedLocal.coefficient p γ a i j x :=
    fun x hx i j => divergenceCoeff_linearized (by omega) p hp γ a x
      (hPos x hx) (hNon x hx) i j
  obtain ⟨v,hv,hva⟩ := exists_continuous_euclidean_extension
    (closure (D.carrier : Set (Space (m+1)))) isClosed_closure a ha
  let G : CalderonN.MetricField (m+1) :=
    fun x => if x ∈ R then linearizedMetric p γ a x else g x
  have hGR : EqOn G (linearizedMetric p γ a) R := fun x hx => if_pos hx
  have hGN : EqOn G g N := by
    intro x hx
    by_cases hxR : x ∈ R
    · change (if x ∈ R then linearizedMetric p γ a x else g x) = g x
      rw [if_pos hxR]
      exact metric_eq_of_divergenceCoeff_eq_at (by omega)
        (linearizedMetric p γ a) g x (hMetric.2 x hxR) (hg.2 x (mem_univ x))
        (fun i j => (hTensor x hxR i j).trans
          (hMatch x ⟨(hRsub hxR).1,hx⟩ i j).symm)
    · exact if_neg hxR
  have hSmooth : CalderonN.SmoothMetric (N ∪ R) G := by
    refine ⟨?_,?_⟩
    · intro i j
      have hSN : ContDiffOn ℝ ∞ (fun x => G x i j) N :=
        ((hg.1 i j).mono (subset_univ N)).congr
          (fun x hx => congrArg (fun M : CalderonN.Mat (m+1) => M i j) (hGN hx))
      have hSR : ContDiffOn ℝ ∞ (fun x => G x i j) R :=
        (hMetric.1 i j).congr
          (fun x hx => congrArg (fun M : CalderonN.Mat (m+1) => M i j) (hGR hx))
      exact hSN.union_of_isOpen hSR hN hR
    · intro x hx
      rcases hx with hx|hx
      · rw [hGN hx]
        exact hg.2 x (mem_univ x)
      · rw [hGR hx]
        exact hMetric.2 x hx
  let T := (((N ∩ (Dhat.carrier : Set (Space (m+1)))) ∩
    exteriorAccessible D.carrier a) ∩ {x | v x ≠ 0}) ∪ R
  have hT : IsOpen T :=
    (((hN.inter Dhat.carrier.isOpen).inter (exteriorAccessible_isOpen _ _)).inter
      (isOpen_ne.preimage hv)).union hR
  have hTN : T ⊆ N ∪ R := by
    intro x hx
    rcases hx with hx|hx
    · exact Or.inl hx.1.1.1
    · exact Or.inr hx
  have hΓT : frontier (D.carrier : Set (Space (m+1))) ⊆ T := by
    intro x hx
    refine Or.inl ⟨⟨⟨hΓN hx,hClosure (frontier_subset_closure hx)⟩,
      boundary_mem_exteriorAccessible D a ha x hx (hne x hx)⟩,?_⟩
    change v x ≠ 0
    rw [hva (frontier_subset_closure hx)]
    exact hne x hx
  refine ⟨v,T,G,hv,hva,hT,hΓT,subset_union_right,?_,?_,hTN,?_,?_,
    hGN,hGR,?_,?_⟩
  · intro x hx
    rcases hx with hx|hx
    · exact hx.1.1.2
    · exact hClosure (subset_closure (hRsub hx).1)
  · intro x hx
    rcases hx with hx|hx
    · exact hx.1.2
    · exact hRA hx
  · intro x hx
    rcases hx with hx|hx
    · exact hx.2
    · rw [hva (subset_closure (hRsub hx).1)]
      exact hNon x hx
  · exact ⟨fun i j => (hSmooth.1 i j).mono hTN,
      fun x hx => hSmooth.2 x (hTN hx)⟩
  · intro x hx
    exact (hva (subset_closure hx.1)).symm
  · intro x hx i j
    rcases hTN hx.2 with hxN|hxR
    · have hh := hMatch x ⟨hx.1,hxN⟩ i j
      simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hGN hxN] using! hh
    · have hh := hTensor x hxR i j
      simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hGR hxR] using! hh

end WeightedCalderon.PhysicalExterior
