module
public import NativeColumnQuadraticMass
public import MetricPowerColumnRoom
public import NativeMetricPointDistributionRestriction
import Mathlib.Tactic

/-! Original native Green data in n>=3 give actual locally-L1 pole columns and
their exact metric-volume point law. Genuine sharp bounds supply quadratic
absolute mass, uniformly before every pole; the actual canonical point inverse
normalizes the derived source coefficient. No supplied column L1/source-law or
point-evaluation certificate. New Codex AI; attributed native,
elliptic point-order and metric foundations reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_native_metric_green_power_column_laws
    (hn : 3 ≤ m+1) (S : Opens E) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set E) g)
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
    ∃ rho R M : ℝ,0<rho ∧ 0<R ∧ R≤1 ∧ 0≤M ∧
      closedBall (0 : E) rho⊆(S : Set E) ∧
      ∃ Ω : Opens E,(Ω : Set E)=ball (0 : E) (rho/2) ∧
      ∃ hgΩ : SmoothMetric (Ω : Set E) g,
        ∀ q∈closedBall (0 : E) (rho/4),
          LocallyIntegrableOn (fun x => G (x,q)*chartVolume g x) (Ω : Set E) ∧
          (∀ r : ℝ,0<r → r≤R →
            (∫ x in closedBall q r,|G (x,q)*chartVolume g x|)≤M*r^2) ∧
          ∀ phi : 𝓓(Ω,ℝ),
            Distribution.ofFun Ω (fun x => G (x,q)*chartVolume g x)
              (volume.restrict (Ω : Set E)) ⊤
              (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hgΩ phi)=phi q := by
  obtain ⟨rho,hrho,hRoom,hBounds⟩ :=
    nativeMetricGreen_exists_sharp_derivative_bounds_all_orders
      hn S g hg T hT hSym G hG hToff h0
  obtain ⟨C,hC,hPower0⟩ := hBounds 0
  have hPower : ∀ x∈closedBall (0 : E) rho,∀ q∈closedBall (0 : E) rho,x≠q →
      |G (x,q)|≤C/dist x q^((m+1)-2) := by
    intro x hx q hq hxq
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.add_zero] using
      hPower0 x hx q hq hxq 0 (by omega)
  obtain ⟨R,M,hR,hR1,hM,hColumns⟩ :=
    exists_metric_power_column_room hn S g hg G hG rho hrho hRoom C hC hPower
  let Ω : Opens E := ⟨ball (0 : E) (rho/2),isOpen_ball⟩
  have hΩS : Ω≤S := by
    intro x hx
    apply hRoom
    have hxn : ‖x‖<rho/2 := by
      change x∈ball (0 : E) (rho/2) at hx
      simpa only [mem_ball,dist_zero_right] using hx
    rw [mem_closedBall,dist_zero_right]
    linarith
  let hgΩ : SmoothMetric (Ω : Set E) g :=
    ⟨fun i j => (hg.1 i j).mono hΩS,fun x hx => hg.2 x (hΩS hx)⟩
  refine ⟨rho,R,M,hrho,hR,hR1,hM,hRoom,Ω,rfl,hgΩ,fun q hq => ?_⟩
  obtain ⟨hqΩ,hBall,hH,hMass⟩ := hColumns q hq
  let U : 𝓓'(Ω,ℝ) :=
    (nativeMetricGreenPointDistribution (Nat.succ_pos m) S g hg T hT q (hΩS hqΩ)).comp
      (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ))
  have hU : ∀ phi : 𝓓(Ω,ℝ),
      U (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hgΩ phi)=phi q :=
    nativeMetricGreenPointDistribution_restricted_negative_test
      (Nat.succ_pos m) S Ω hΩS g hg hgΩ T hT hSym q hqΩ
  have hRead :
      U.comp (TestFunction.monoCLM ℝ :
        𝓓(⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ))=
      Distribution.ofFun ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
        (fun x => G (x,q)*chartVolume g x)
        (volume.restrict ((Ω : Set E) \ {q})) ⊤ :=
    nativeMetricGreenPointDistribution_restricted_punctured_reading
      (Nat.succ_pos m) S Ω hΩS g hg T hT hSym G hG hToff q hqΩ
  refine ⟨hH,hMass,?_⟩
  exact native_column_point_law_of_quadratic_mass Ω g hgΩ q hqΩ U hU
    (fun x => G (x,q)*chartVolume g x) hH hRead R hR hR1 hBall M hM hMass

end WeightedCalderon.DistributionRegularity
