module

public import NativeMetricGreenColumnDistribution
public import LocalNativeTestMultiplier
public import NativeMetricGreenOffDiagonalPotential
public import Proof.CalderonN.GreenWeak

/-! Genuine compact-cutoff source correction for two-domain native Green
comparison. The cutoff test is constructed from a function smooth ONLY on the
smaller open set. The actual LF point distribution and compact inverse prove
the correction sign; a true local PDE makes the residual avoid the plateau.
This is a generic intermediate ingredient for manuscript Lemma 5.2, not its
complete diagonal comparison. Reuse: attributed Palomar native source proofs,
Mathlib LF linearity/support topology (Apache-2.0), and pinned BSD-3-Clause
OpenAICalderon local Laplace calculus. AI author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeMetricGreenDifferenceCutoff
    (S B : Opens E) (hBS : B ≤ S) (u : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (B : Set E)) (χ : 𝓓(B,ℝ)) : 𝓓(S,ℝ) :=
  enlargeNativeTest hBS (localNativeTestProduct B u hu χ)

theorem nativeMetricGreenDifferenceCutoff_apply
    (S B : Opens E) (hBS : B ≤ S) (u : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (B : Set E)) (χ : 𝓓(B,ℝ)) (x : E) :
    nativeMetricGreenDifferenceCutoff S B hBS u hu χ x = χ x*u x := rfl

def nativeMetricGreenDifferenceResidual
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (B : Opens E) (hBS : B ≤ S) (u : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (B : Set E)) (χ f : 𝓓(B,ℝ)) : 𝓓(S,ℝ) :=
  nativeMetricNegativeTestCLM hn S g hg
    (nativeMetricGreenDifferenceCutoff S B hBS u hu χ) - enlargeNativeTest hBS f

theorem nativeMetricGreenDifferenceResidual_zero_on_plateau
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (B : Opens E) (hBS : B ≤ S) (u : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (B : Set E)) (χ f : 𝓓(B,ℝ))
    {U : Set E} (hU : IsOpen U) (hUB : U ⊆ (B : Set E))
    (hχ : EqOn (fun x => χ x) (fun _ => 1) U)
    (hPDE : EqOn (fun x => -laplace g u x) (fun x => f x) (B : Set E)) :
    EqOn (fun x => nativeMetricGreenDifferenceResidual hn S g hg B hBS u hu χ f x)
      (fun _ => 0) U := by
  intro x hx
  have heq : EqOn
      (fun y => nativeMetricGreenDifferenceCutoff S B hBS u hu χ y) u U := by
    intro y hy
    change χ y*u y = u y
    have hc : χ y = 1 := hχ hy
    rw [hc,one_mul]
  have hl := laplace_congrOn hU (g := g) (h := g) (fun _ _ => rfl) heq hx
  change nativeMetricNegativeTestCLM hn S g hg
      (nativeMetricGreenDifferenceCutoff S B hBS u hu χ) x-f x = 0
  rw [nativeMetricNegativeTestCLM_apply,hl]
  have hp : -laplace g u x = f x := hPDE (hUB hx)
  exact sub_eq_zero.mpr hp

theorem nativeMetricGreenDifferenceResidual_tsupport_avoids_plateau
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (B : Opens E) (hBS : B ≤ S) (u : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (B : Set E)) (χ f : 𝓓(B,ℝ))
    {U : Set E} (hU : IsOpen U) (hUB : U ⊆ (B : Set E))
    (hχ : EqOn (fun x => χ x) (fun _ => 1) U)
    (hPDE : EqOn (fun x => -laplace g u x) (fun x => f x) (B : Set E)) :
    tsupport (nativeMetricGreenDifferenceResidual hn S g hg B hBS u hu χ f : E → ℝ)
      ⊆ Uᶜ := by
  apply closure_minimal ?_ hU.isClosed_compl
  intro x hx hxU
  change nativeMetricGreenDifferenceResidual hn S g hg B hBS u hu χ f x ≠ 0 at hx
  exact hx (nativeMetricGreenDifferenceResidual_zero_on_plateau
    hn S g hg B hBS u hu χ f hU hUB hχ hPDE hxU)

theorem nativeMetricGreenDifference_source_correction
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T Ψ = T (nativeProductTestSwap S S Ψ))
    (B : Opens E) (hBS : B ≤ S) (u : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (B : Set E)) (χ f : 𝓓(B,ℝ))
    (q : E) (hq : q ∈ (S : Set E)) :
    nativeMetricGreenSourcePotential hn S g hg T hT (enlargeNativeTest hBS f) q -
      χ q*u q =
        -nativeMetricGreenSourcePotential hn S g hg T hT
          (nativeMetricGreenDifferenceResidual hn S g hg B hBS u hu χ f) q := by
  let ψ := nativeMetricGreenDifferenceCutoff S B hBS u hu χ
  have hline := map_sub (nativeMetricGreenPointDistribution hn S g hg T hT q hq)
    (nativeMetricNegativeTestCLM hn S g hg ψ) (enlargeNativeTest hBS f)
  simp only [nativeMetricGreenPointDistribution_apply] at hline
  rw [nativeMetricGreenSourcePotential_compact_inverse hn S g hg T hT hSym ψ hq] at hline
  change nativeMetricGreenSourcePotential hn S g hg T hT
      (nativeMetricGreenDifferenceResidual hn S g hg B hBS u hu χ f) q =
    χ q*u q-nativeMetricGreenSourcePotential hn S g hg T hT (enlargeNativeTest hBS f) q at hline
  linarith

end WeightedCalderon.DistributionRegularity
end
