module

public import GeometricTraceDatum
public import PDE.Spaces.Sobolev.Calculus.Differentiation.ClassicalToWeak
public import PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Uniqueness

/-! The genuine weak-gradient witness agrees locally with the actual
classical gradient wherever the represented function is smooth. Both weak
coordinate derivatives are actual distributional derivatives, so the
attributed uniqueness theorem applies on the true intersection domain.
There is no gradient-identification or higher-integrability certificate.
Author: Codex AI. Reuses PDEAtlas Team Apache-2.0
classical-to-weak and weak-derivative uniqueness at the pinned port, together
with the previously checked actual weak-to-native coordinate bridge. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology Gradient ENNReal

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem MemW1p.gradient_eq_classical_on_smooth_window
    {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) (U : Set (Space n)) (hU : IsOpen U)
    (huU : ContDiffOn ℝ ∞ u U) :
    ∀ᵐ x ∂domainMeasure Ω, x ∈ U → g x = gradient u x := by
  let R : Set (Space n) := (Ω : Set (Space n)) ∩ U
  have hR : IsOpen R := Ω.isOpen.inter hU
  have hrows (i : Fin n) :
      (fun x ↦ g x i) =ᵐ[SobolevSpace.domainMeasure n R] PDE.partialDeriv i u := by
    have hw := SobolevSpace.HasWeakDerivativeOn.mono hR.measurableSet
      (show R ⊆ (Ω : Set (Space n)) from inter_subset_left) (hu.coordinate_weakDerivative i)
    have hc := SobolevSpace.hasWeakDerivativeOn_of_contDiffAt_one hR
      (fun x hx ↦ (huU.contDiffAt (hU.mem_nhds hx.2)).of_le (by simp)) i
    exact hw.unique_ae hR hc
  have heq : g =ᵐ[volume.restrict R] gradient u := by
    filter_upwards [ae_all_iff.mpr hrows] with x hx
    ext i
    exact (hx i).trans (PDE.gradient_apply_eq_partialDeriv u x i).symm
  have hev : ∀ᵐ x ∂volume, x ∈ R → g x = gradient u x :=
    (ae_restrict_iff' hR.measurableSet).mp heq
  change ∀ᵐ x ∂volume.restrict (Ω : Set (Space n)), x ∈ U → g x = gradient u x
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hev] with x hx hxΩ hxU
  exact hx ⟨hxΩ,hxU⟩

end WeightedCalderon.WeakProblem
