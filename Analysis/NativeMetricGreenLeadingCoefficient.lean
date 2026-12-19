module
public import NativeMetricGreenNormalNewtonianRemainder
public import NormalNewtonianLeadingCoefficient
import Mathlib.Tactic

/-! Exact leading metric-quadratic singularity of the ORIGINAL native Green
scalar in every n>=3. Both the native-to-normal remainder and the exact
normal leading coefficient are PROVED: neither is a caller assumption.
A genuine local metric germ agrees with the original metric on the protected
room, so the displayed formula uses ORIGINAL g and SAME G.
ONE radius and constant precede BOTH points. Codex AI; Root's
separate exact normal leading coefficient is imported and attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN PotentialTheory
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local instance : Nontrivial (Fin (m+3)) := Fin.nontrivial_iff_two_le.mpr (by omega)
local notation "E" => X (m+3)

theorem exists_native_metric_green_uniform_metric_quadratic_leading_bound
    (S : Opens E) (g : MetricField (m+3)) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (by omega) S S g hg psi)=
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
    ∃ r C : ℝ,0<r ∧ 0≤C ∧ closedBall (0 : E) r⊆(S : Set E) ∧
      ∀ x∈closedBall (0 : E) r,∀ q∈closedBall (0 : E) r,x≠q →
        dist x q^(m+1)*
          |G (x,q)-(1/(((m+1 : ℕ) : ℝ)*PDE.Analysis.unitSphereArea (m+3)))/
            (Real.sqrt (metricPair g q (x-q) (x-q)))^(m+1)|≤C*dist x q := by
  obtain ⟨g0,U,K,Ω,expMap,Rn,t,s,r,Cn,D,Z,hg0,hU,h0U,hUS,hEq,hK,hΩ,hKΩ,hcΩ,
    hRn,hExp,hN,ht,htRn,hs,hr,hrs,hCn,hD,hZ,hRoom,hCenters,hBsU,hRight,hDiag,hRem⟩ :=
    exists_native_metric_green_normal_newtonian_remainder S g hg T hT hSym G hG hToff h0
  obtain ⟨Cm,hCm,hModel⟩ := normalNewtonian_uniform_metric_quadratic_leading_bound
    g0 hg0 K Ω expMap hExp Rn hN 0 s t ht.le D Z hD hZ hRoom hCenters
      (fun p hp => (hRight p hp).1.le) (fun p hp => (hRight p hp).2) hDiag
  have hSmall : closedBall (0 : E) r⊆closedBall (0 : E) s :=
    closedBall_subset_closedBall hrs.le
  refine ⟨r,Cn+Cm,hr,add_nonneg hCn hCm,hSmall.trans (hBsU.trans hUS),?_⟩
  intro x hx q hq hxq
  have hNormModel := hModel x (hSmall hx) q (hSmall hq) hxq
  have hMetric : metricPair g0 q (x-q) (x-q)=metricPair g q (x-q) (x-q) := by
    unfold metricPair
    rw [hEq (hBsU (hSmall hq))]
  rw [hMetric] at hNormModel
  let L : ℝ := (1/(((m+1 : ℕ) : ℝ)*PDE.Analysis.unitSphereArea (m+3)))/
    (Real.sqrt (metricPair g q (x-q) (x-q)))^(m+1)
  have hTriangle : |G (x,q)-L|≤
      ‖G (x,q)-fundamentalSolution (m+3) (Z (x,q))‖+
        |fundamentalSolution (m+3) (Z (x,q))-L| := by
    calc
      _ =|(G (x,q)-fundamentalSolution (m+3) (Z (x,q)))+
          (fundamentalSolution (m+3) (Z (x,q))-L)| := by congr 1; ring
      _ ≤|G (x,q)-fundamentalSolution (m+3) (Z (x,q))|+
          |fundamentalSolution (m+3) (Z (x,q))-L| := abs_add_le _ _
      _ =_ := by rw [Real.norm_eq_abs]
  change dist x q^(m+1)*|G (x,q)-L|≤(Cn+Cm)*dist x q
  calc
    _ ≤dist x q^(m+1)*(‖G (x,q)-fundamentalSolution (m+3) (Z (x,q))‖+
        |fundamentalSolution (m+3) (Z (x,q))-L|) :=
      mul_le_mul_of_nonneg_left hTriangle (pow_nonneg dist_nonneg _)
    _ =dist x q^(m+1)*‖G (x,q)-fundamentalSolution (m+3) (Z (x,q))‖+
        dist x q^(m+1)*|fundamentalSolution (m+3) (Z (x,q))-L| := mul_add _ _ _
    _ ≤Cn*dist x q+Cm*dist x q := add_le_add (hRem x hx q hq hxq) hNormModel
    _ =(Cn+Cm)*dist x q := by ring

end WeightedCalderon.DistributionRegularity
