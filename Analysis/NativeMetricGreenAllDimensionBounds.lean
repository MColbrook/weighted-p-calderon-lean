module
public import PlanarNativeMetricSharpDerivatives
public import NativeMetricGreenSharpDerivativeBounds
public import NativeMetricGreenDerivativeBounds
import Mathlib.Tactic

/-! Original-native local singularities in every source dimension n>=2, with ONE
radius before ALL orders. The planar log-value and positive joint derivatives
are distinguished from n>=3 all-order power bounds. Uniform dilated jets are
also derived on EVERY actual bounded positive-separation product-space set.
No value, coefficient, source, inverse or uniform estimate certificate is input.
New AI assembly: Codex AI; root's separately reviewed sharp
n>=3 and conditional planar bridges retain their attributed proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace Metric CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem nativeMetricGreen_local_singularity_bounds_all_orders
    (hn : 2 ≤ m+1)
    (S : Opens E) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi = T (nativeProductTestSwap S S psi))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E × E => chartVolume g p.1 * G p * chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (h0 : (0 : E) ∈ (S : Set E)) :
    ∃ rho > 0,closedBall (0 : E) rho ⊆ (S : Set E) ∧
      ((m+1=2) → ∃ C0 : ℝ,0 ≤ C0 ∧
        ∀ x ∈ closedBall (0 : E) rho,∀ y ∈ closedBall (0 : E) rho,x ≠ y →
          |G (x,y)+(2*Real.pi)⁻¹*Real.log (dist x y)| ≤ C0) ∧
      ∀ j : ℕ,∃ C : ℝ,0 ≤ C ∧
        (((m+1)=2) → ∀ x ∈ closedBall (0 : E) rho,
          ∀ y ∈ closedBall (0 : E) rho,x ≠ y →
            ∀ k : ℕ,0 < k → k ≤ j → ‖iteratedFDeriv ℝ k G (x,y)‖ ≤ C/dist x y^k) ∧
        ((3 ≤ m+1) → ∀ x ∈ closedBall (0 : E) rho,
          ∀ y ∈ closedBall (0 : E) rho,x ≠ y →
            ∀ k ≤ j,‖iteratedFDeriv ℝ k G (x,y)‖ ≤ C/dist x y^(((m+1)-2)+k)) := by
  by_cases h3 : 3 ≤ m+1
  · obtain ⟨rho,hrho,hBall,hAll⟩ :=
      nativeMetricGreen_exists_sharp_derivative_bounds_all_orders
        h3 S g hg T hT hSym G hG hToff h0
    refine ⟨rho,hrho,hBall,?_,?_⟩
    · intro h2
      omega
    · intro j
      obtain ⟨C,hC,hj⟩ := hAll j
      exact ⟨C,hC,(fun h2 => by omega),(fun _ => hj)⟩
  · have hm : m=1 := by omega
    subst m
    obtain ⟨rho,hrho,hBall,hLog,hAll⟩ :=
      nativeMetricGreen_planar_sharp_bounds_all_orders S g hg T hT hSym G hG hToff h0
    refine ⟨rho,hrho,hBall,(fun _ => hLog),?_⟩
    intro j
    obtain ⟨C,hC,hj⟩ := hAll j
    exact ⟨C,hC,(fun _ => hj),(fun h3 => by omega)⟩

theorem nativeMetricGreen_uniform_dilation_on_bounded_separated_sets
    (hn : 3 ≤ m+1)
    (S : Opens E) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi = T (nativeProductTestSwap S S psi))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E × E => chartVolume g p.1 * G p * chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (h0 : (0 : E) ∈ (S : Set E))
    (D : Set (E × E)) (hD : Bornology.IsBounded D)
    (delta : ℝ) (hdelta : 0 < delta)
    (hSep : ∀ p ∈ D,delta ≤ dist p.1 p.2) (j : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ lam in nhds (0 : ℝ),0 < lam →
      ∀ p ∈ D,∀ k ≤ j,‖iteratedFDeriv ℝ k (dilatedGreen G lam) p‖ ≤ C := by
  obtain ⟨B,hB⟩ := hD.exists_norm_le
  obtain ⟨C,hC,hNear⟩ :=
    nativeMetricGreen_exists_eventually_dilated_derivative_bounds
      hn S g hg T hT hSym G hG hToff h0 B delta hdelta j
  refine ⟨C,hC,?_⟩
  filter_upwards [hNear] with lam hLam hpos
  intro p hp k hk
  have hb : max ‖p.1‖ ‖p.2‖ ≤ B := hB p hp
  have hx : p.1 ∈ closedBall (0 : E) B :=
    mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hb)
  have hy : p.2 ∈ closedBall (0 : E) B :=
    mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hb)
  exact hLam hpos p.1 hx p.2 hy (hSep p hp) k hk

end WeightedCalderon.DistributionRegularity
