module
public import NativeMetricGreenCenteredLeadingCoefficient
public import NativeMetricGreenAllDimensionBounds
import Mathlib.Tactic

/-! Usual local Green singularity with its EXACT original metric leading
coefficient, retaining n=2 bounded log remainder and ONE room before ALL joint
derivative orders. The n>=3 leading estimate is constructed from original native
data, not supplied as a premise. New AI assembly Codex AI.
The separately reviewed bounds, native translation and exact normal
coefficient proofs retain their attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "E" => X (m+1)

theorem nativeMetricGreen_n3_metric_quadratic_leading_bound_at_center
    (hn : 3≤ m+1)
    (S : Opens E) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg psi)=
        ∫ x,psi (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi=T (nativeProductTestSwap S S psi))
    (G : E×E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))=
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E×E => chartVolume g p.1*G p*chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E×E))) ⊤)
    (a : E) (ha : a∈(S : Set E)) :
    ∃ r C : ℝ,0<r ∧ 0≤C ∧ closedBall a r⊆(S : Set E) ∧
      ∀ x∈closedBall a r,∀ q∈closedBall a r,x≠q →
        dist x q^((m+1)-2)*
          |G (x,q)-(1/((((m+1)-2 : ℕ) : ℝ)*PDE.Analysis.unitSphereArea (m+1)))/
            (Real.sqrt (metricPair g q (x-q) (x-q)))^((m+1)-2)|≤C*dist x q := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ,m=k+2 := ⟨m-2,by omega⟩
  subst m
  simpa only [show (k+2+1)-2=k+1 by omega] using
    exists_native_metric_green_metric_quadratic_leading_bound_at_center
      (m := k) S g hg T hT hSym G hG hToff a ha

theorem nativeMetricGreen_local_singularity_and_leading_all_orders
    (hn : 2≤ m+1)
    (S : Opens E) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg psi)=
        ∫ x,psi (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi=T (nativeProductTestSwap S S psi))
    (G : E×E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))=
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E×E => chartVolume g p.1*G p*chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E×E))) ⊤)
    (h0 : (0 : E)∈(S : Set E)) :
    ∃ rho>0,closedBall (0 : E) rho⊆(S : Set E) ∧
      ((m+1=2) → ∃ C0 : ℝ,0≤C0 ∧
        ∀ x∈closedBall (0 : E) rho,∀ q∈closedBall (0 : E) rho,x≠q →
          |G (x,q)+(2*Real.pi)⁻¹*Real.log (dist x q)|≤C0) ∧
      ((3≤ m+1) → ∃ C0 : ℝ,0≤C0 ∧
        ∀ x∈closedBall (0 : E) rho,∀ q∈closedBall (0 : E) rho,x≠q →
          dist x q^((m+1)-2)*
            |G (x,q)-(1/((((m+1)-2 : ℕ) : ℝ)*PDE.Analysis.unitSphereArea (m+1)))/
              (Real.sqrt (metricPair g q (x-q) (x-q)))^((m+1)-2)|≤C0*dist x q) ∧
      ∀ j : ℕ,∃ C : ℝ,0≤C ∧
        ((m+1=2) → ∀ x∈closedBall (0 : E) rho,∀ q∈closedBall (0 : E) rho,x≠q →
          ∀ k : ℕ,0<k → k≤j → ‖iteratedFDeriv ℝ k G (x,q)‖≤C/dist x q^k) ∧
        ((3≤ m+1) → ∀ x∈closedBall (0 : E) rho,∀ q∈closedBall (0 : E) rho,x≠q →
          ∀ k≤j,‖iteratedFDeriv ℝ k G (x,q)‖≤C/dist x q^(((m+1)-2)+k)) := by
  obtain ⟨rho0,hrho0,hRoom0,hLog0,hAll0⟩ :=
    nativeMetricGreen_local_singularity_bounds_all_orders hn S g hg T hT hSym G hG hToff h0
  by_cases h3 : 3≤ m+1
  · obtain ⟨r1,C0,hr1,hC0,hRoom1,hLeading⟩ :=
      nativeMetricGreen_n3_metric_quadratic_leading_bound_at_center
        h3 S g hg T hT hSym G hG hToff 0 h0
    let rho : ℝ := min rho0 r1
    have hRho : 0<rho := lt_min hrho0 hr1
    have hS0 : closedBall (0 : E) rho⊆closedBall (0 : E) rho0 :=
      closedBall_subset_closedBall (min_le_left _ _)
    have hS1 : closedBall (0 : E) rho⊆closedBall (0 : E) r1 :=
      closedBall_subset_closedBall (min_le_right _ _)
    refine ⟨rho,hRho,hS0.trans hRoom0,?_,?_,?_⟩
    · intro h2
      omega
    · intro _h3
      exact ⟨C0,hC0,fun x hx q hq hne => hLeading x (hS1 hx) q (hS1 hq) hne⟩
    · intro j
      obtain ⟨C,hC,h2Bounds,h3Bounds⟩ := hAll0 j
      refine ⟨C,hC,?_,?_⟩
      · intro h2 x hx q hq hne k hk hkj
        exact h2Bounds h2 x (hS0 hx) q (hS0 hq) hne k hk hkj
      · intro h3' x hx q hq hne k hkj
        exact h3Bounds h3' x (hS0 hx) q (hS0 hq) hne k hkj
  · refine ⟨rho0,hrho0,hRoom0,hLog0,?_,hAll0⟩
    intro h3'
    exact False.elim (h3 h3')

end WeightedCalderon.DistributionRegularity
