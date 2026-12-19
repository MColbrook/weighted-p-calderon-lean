module
public import NativeMetricGreenLeadingCoefficient
public import NativeMetricGreenTranslation
import Mathlib.Tactic

/-! Exact leading singularity at ANY original physical center.
The TRUE native product distribution/metric/reading translation is constructed
by the independently reviewed translation chain; its actual unit Jacobian and
both full product laws are retained. Transport back identifies ORIGINAL SAME G,
ORIGINAL g and ordinary physical differences in the displayed formula.
No translated-output-only or leading-coefficient premise.
New assembly Codex AI; Root's genuine translation is attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local notation "E" => X (m+3)

theorem exists_native_metric_green_metric_quadratic_leading_bound_at_center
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
    (a : E) (ha : a∈(S : Set E)) :
    ∃ r C : ℝ,0<r ∧ 0≤C ∧ closedBall a r⊆(S : Set E) ∧
      ∀ x∈closedBall a r,∀ q∈closedBall a r,x≠q →
        dist x q^(m+1)*
          |G (x,q)-(1/(((m+1 : ℕ) : ℝ)*PDE.Analysis.unitSphereArea (m+3)))/
            (Real.sqrt (metricPair g q (x-q) (x-q)))^(m+1)|≤C*dist x q := by
  obtain ⟨hGt,hSymt,hTt,_hTsecond,hTofft⟩ :=
    native_metric_green_translation (by omega) S g hg T hT hSym G hG hToff a
  let St := nativeTranslatedDomain S a
  let gt := nativeTranslatedMetric g a
  let Tt := nativeTranslatedProductDistribution S T a
  let Gt := nativeTranslatedGreen G a
  have hgt : SmoothMetric (St : Set E) gt := smoothMetric_nativeTranslated hg a
  have hzero : (0 : E)∈(St : Set E) := by
    change (0 : E)+a∈(S : Set E)
    simpa only [zero_add] using ha
  obtain ⟨r,C,hr,hC,hRoom,hBound⟩ :=
    exists_native_metric_green_uniform_metric_quadratic_leading_bound
      St gt hgt Tt hTt hSymt Gt hGt hTofft hzero
  have hBall (x : E) (hx : x∈closedBall a r) :
      x-a∈closedBall (0 : E) r := by
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx
  have hRoomA : closedBall a r⊆(S : Set E) := by
    intro x hx
    have hh := hRoom (hBall x hx)
    change (x-a)+a∈(S : Set E) at hh
    simpa only [sub_add_cancel] using hh
  refine ⟨r,C,hr,hC,hRoomA,?_⟩
  intro x hx q hq hxq
  have hne : x-a≠q-a := by
    intro he
    have hh := congrArg (fun z : E => z+a) he
    exact hxq (by simpa only [sub_add_cancel] using hh)
  have hb := hBound (x-a) (hBall x hx) (q-a) (hBall q hq) hne
  have hDelta : (x-a)-(q-a)=x-q := by abel
  have hDist : dist (x-a) (q-a)=dist x q := by
    rw [dist_eq_norm,dist_eq_norm,hDelta]
  have hValue : Gt (x-a,q-a)=G (x,q) := by
    change G ((x-a)+a,(q-a)+a)=G (x,q)
    rw [sub_add_cancel,sub_add_cancel]
  have hMetric :
      metricPair gt (q-a) ((x-a)-(q-a)) ((x-a)-(q-a))=
        metricPair g q (x-q) (x-q) := by
    rw [hDelta]
    simp only [gt,nativeTranslatedMetric,metricPair,sub_add_cancel]
  rw [hDist,hValue,hMetric] at hb
  exact hb

end WeightedCalderon.DistributionRegularity
