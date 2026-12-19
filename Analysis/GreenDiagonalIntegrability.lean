module

public import OffDiagonalSmoothExtension
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! True local Lebesgue integrability through a diagonal or a fixed pole
from genuine locally integrable models and proved smooth differences.
The null diagonal/point is discarded only in an AE equality. The generic
localization lemmas are later instantiated by constructed DJ kernels;
no pole L2 assertion or positivity is required. New proof: Codex AI
Codex AI; reuses Mathlib local integrability and measure APIs. -/

@[expose] public section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource
open scoped Topology
variable {n : ℕ} [NeZero n]

 theorem locallyIntegrableOn_of_open_localization
    {E : Type} [MeasurableSpace E] [TopologicalSpace E] {μ : Measure E}
    (f : E → ℝ) (R : Set E)
    (hlocal : ∀ x ∈ R, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ LocallyIntegrableOn f U μ) :
    LocallyIntegrableOn f R μ := by
  intro x hx
  obtain ⟨U,hU,hxU,hi⟩ := hlocal x hx
  have h := hi x hxU
  rw [hU.nhdsWithin_eq hxU] at h
  exact h.filter_mono nhdsWithin_le_nhds

 theorem kernel_locallyIntegrable_joint_of_diagonal_models
    (R : Set (Space n)) (hR : IsOpen R) (G : Space n × Space n → ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (regularOffDiagonal R))
    (hdiag : ∀ q ∈ R, ∃ W : Set (Space n), IsOpen W ∧ q ∈ W ∧ W ⊆ R ∧
      ∃ (M H : Space n × Space n → ℝ), LocallyIntegrableOn M (W ×ˢ W) ∧
        ContinuousOn H (W ×ˢ W) ∧
        ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G (x,y) - M (x,y) = H (x,y)) :
    LocallyIntegrableOn G (R ×ˢ R) := by
  apply locallyIntegrableOn_of_open_localization G (R ×ˢ R)
  intro z hz
  by_cases hne : z.1 ≠ z.2
  · refine ⟨regularOffDiagonal R,regularOffDiagonal_isOpen R hR,⟨hz.1,hz.2,hne⟩,?_⟩
    exact hG.continuousOn.locallyIntegrableOn (regularOffDiagonal_isOpen R hR).measurableSet
  · have heq : z.1 = z.2 := not_not.mp hne
    obtain ⟨W,hW,hzW,hWR,M,H,hM,hH,hGH⟩ := hdiag z.1 hz.1
    refine ⟨W ×ˢ W,hW.prod hW,⟨hzW,heq ▸ hzW⟩,?_⟩
    have hsum : LocallyIntegrableOn (fun w => M w + H w) (W ×ˢ W) :=
      hM.add (hH.locallyIntegrableOn (hW.prod hW).measurableSet)
    apply hsum.congr
    filter_upwards [ae_restrict_mem (hW.prod hW).measurableSet,
      ae_restrict_of_ae (euclidean_ae_off_diagonal (n := n))] with w hw hne
    have h := hGH w.1 hw.1 w.2 hw.2 hne
    linarith

 theorem function_locallyIntegrable_of_pole_model
    (R : Set (Space n)) (hR : IsOpen R) (q : Space n) (hq : q ∈ R)
    (g : Space n → ℝ) (hg : ContinuousOn g (R \ {q}))
    (W : Set (Space n)) (hW : IsOpen W) (hqW : q ∈ W)
    (M H : Space n → ℝ) (hM : LocallyIntegrableOn M W) (hH : ContinuousOn H W)
    (hmodel : ∀ x ∈ W, x ≠ q → g x - M x = H x) :
    LocallyIntegrableOn g R := by
  apply locallyIntegrableOn_of_open_localization g R
  intro x hx
  by_cases heq : x = q
  · subst x
    refine ⟨W,hW,hqW,?_⟩
    have hsum : LocallyIntegrableOn (fun y => M y + H y) W :=
      hM.add (hH.locallyIntegrableOn hW.measurableSet)
    apply hsum.congr
    have hne : ∀ᵐ y ∂(volume : Measure (Space n)), y ≠ q := by simp [ae_iff]
    filter_upwards [ae_restrict_mem hW.measurableSet,ae_restrict_of_ae hne] with y hy hne
    have h := hmodel y hy hne
    linarith
  · refine ⟨R \ {q},hR.sdiff isClosed_singleton,⟨hx,by simpa only [mem_singleton_iff] using heq⟩,?_⟩
    exact hg.locallyIntegrableOn (hR.sdiff isClosed_singleton).measurableSet

end WeightedCalderon.GreenSource
end
