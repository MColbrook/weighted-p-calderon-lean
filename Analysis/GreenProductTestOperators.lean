module

public import GreenKernelDistributions
public import JointSliceGradient
public import SupportedSmoothExtension

/-!
# Actual compact product tests for the first DJ operator

The first-variable gradient is the literal Frechet gradient of the slice.
A genuine compact product test makes its DJ flux globally smooth and compact,
although the coefficients are assumed smooth and noncritical only on R.
The true first-variable negative divergence is again an actual compact product
test with support inside the original support. No operator/test or
distributional-equation certificate is assumed.

Reuse: pinned Mathlib calculus and test functions (Apache-2.0), the attributed
actual slice-gradient and compact zero-extension proofs.
New assembly: Codex AI. This is operator calculus, not yet the Green
product-distribution differential equation.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

def firstProductGradient (f : Space n × Space n → ℝ)
    (z : Space n × Space n) : Space n :=
  gradient (fun x => f (x,z.2)) z.1

def firstProductFlux (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (f : Space n × Space n → ℝ) (z : Space n × Space n) : Space n :=
  fluxDerivative p (γ z.1) (a z.1) (firstProductGradient f z)

def firstProductForcing (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (f : Space n × Space n → ℝ) (z : Space n × Space n) : ℝ :=
  -(∑ i : Fin n, fderiv ℝ (fun w => firstProductFlux p γ a f w i) z
    ((EuclideanSpace.single i 1),0))

theorem firstProductFlux_smooth_compact
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (firstProductFlux p γ a φ) ∧
      HasCompactSupport (firstProductFlux p γ a φ) ∧
      tsupport (firstProductFlux p γ a φ) ⊆ tsupport (φ : Space n × Space n → ℝ) := by
  have hlocal : ContDiffOn ℝ (⊤ : ℕ∞) (firstProductFlux p γ a φ) (R ×ˢ R) := by
    have hA := NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical
      R hR p γ a hγ ha hne
    exact (hA.comp contDiffOn_fst (fun _ hz => hz.1)).clm_apply
      (firstSlice_gradient_contDiffOn R R hR hR φ φ.contDiff.contDiffOn)
  have hzero (z : Space n × Space n)
      (hz : z ∉ tsupport (φ : Space n × Space n → ℝ)) :
      firstProductFlux p γ a φ z = 0 := by
    have he : (φ : Space n × Space n → ℝ) =ᶠ[𝓝 z] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hz
    have hs : (fun x : Space n => φ (x,z.2)) =ᶠ[𝓝 z.1] fun _ => 0 :=
      he.comp_tendsto
        ((continuous_id.prodMk (continuous_const (y := z.2))).continuousAt)
    have hg : gradient (fun x : Space n => φ (x,z.2)) z.1 = 0 := by
      rw [hs.gradient_eq,gradient_fun_const]
    simp only [firstProductFlux,firstProductGradient,hg,map_zero]
  have hfull := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact
    (R ×ˢ R) (tsupport (φ : Space n × Space n → ℝ)) (hR.prod hR)
    φ.hasCompactSupport φ.tsupport_subset (firstProductFlux p γ a φ) hlocal hzero
  refine ⟨hfull.1,hfull.2,?_⟩
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hout
  exact hz (hzero z hout)

theorem firstProductForcing_smooth_compact
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (firstProductForcing p γ a φ) ∧
      HasCompactSupport (firstProductForcing p γ a φ) ∧
      tsupport (firstProductForcing p γ a φ) ⊆ tsupport (φ : Space n × Space n → ℝ) := by
  obtain ⟨hF,hFc,hFs⟩ := firstProductFlux_smooth_compact R hR p γ a hγ ha hne φ
  have hder (i : Fin n) :
      tsupport (fun z : Space n × Space n =>
        fderiv ℝ (fun w => firstProductFlux p γ a φ w i) z
          ((EuclideanSpace.single i 1),0)) ⊆ tsupport (φ : Space n × Space n → ℝ) :=
    (tsupport_fderiv_apply_subset ℝ _).trans
      ((tsupport_comp_subset (g := fun v : Space n => v i) rfl _).trans hFs)
  have hzero (z : Space n × Space n)
      (hz : z ∉ tsupport (φ : Space n × Space n → ℝ)) :
      firstProductForcing p γ a φ z = 0 := by
    unfold firstProductForcing
    have hsum : (∑ i : Fin n, fderiv ℝ (fun w => firstProductFlux p γ a φ w i) z
        ((EuclideanSpace.single i 1),0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hnot : z ∉ tsupport (fun w : Space n × Space n =>
          fderiv ℝ (fun t => firstProductFlux p γ a φ t i) w
            ((EuclideanSpace.single i 1),0)) := fun hs => hz (hder i hs)
      exact image_eq_zero_of_notMem_tsupport
        (f := fun w : Space n × Space n =>
          fderiv ℝ (fun t => firstProductFlux p γ a φ t i) w
            ((EuclideanSpace.single i 1),0)) hnot
    rw [hsum,neg_zero]
  have hs : ContDiff ℝ (⊤ : ℕ∞) (firstProductForcing p γ a φ) := by
    apply ContDiff.neg
    apply ContDiff.sum
    intro i hi
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
    exact (hc.fderiv_right (by simp)).clm_apply contDiff_const
  refine ⟨hs,BoundaryRapid.hasCompactSupport_of_zero_off_compact
    (tsupport (φ : Space n × Space n → ℝ)) φ.hasCompactSupport _ hzero,?_⟩
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hout
  exact hz (hzero z hout)

def firstProductTestForcing
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    𝓓(kernelProductDomain R hR,ℝ) :=
  let h := firstProductForcing_smooth_compact R hR p γ a hγ ha hne φ
  ⟨firstProductForcing p γ a φ,h.1,h.2.1,h.2.2.trans φ.tsupport_subset⟩

end WeightedCalderon.GreenSource
