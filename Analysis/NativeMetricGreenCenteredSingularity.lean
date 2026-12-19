module
public import NativeMetricGreenLeadingBounds
public import NativeMetricGreenTranslation
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic

/-! The usual local Green singularity at EVERY physical center, with ONE room
before ALL joint derivative orders. Genuine full native translation retains the
actual metric-volume source, symmetry and SAME scalar reading. Mathlib's exact
translation rule for iterated Frechet derivatives has factor one.
New Codex AI; the existing native and parametrix proofs
retain their attribution. This is a disjoint strengthening of the frozen
origin-centered assembly, with no leading/derivative certificate as input. -/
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

theorem nativeTranslatedGreen_iteratedFDeriv (G : E×E → ℝ)
    (a : E) (k : ℕ) (p : E×E) :
    iteratedFDeriv ℝ k (nativeTranslatedGreen G a) p=
      iteratedFDeriv ℝ k G (p.1+a,p.2+a) := by
  change iteratedFDeriv ℝ k (fun z : E×E => G (z+(a,a))) p=
    iteratedFDeriv ℝ k G (p+(a,a))
  exact iteratedFDeriv_comp_add_right k (a,a) p

theorem nativeMetricGreen_local_singularity_all_orders_at_center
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
    (a : E) (ha : a∈(S : Set E)) :
    ∃ rho>0,closedBall a rho⊆(S : Set E) ∧
      ((m+1=2) → ∃ C0 : ℝ,0≤C0 ∧
        ∀ x∈closedBall a rho,∀ q∈closedBall a rho,x≠q →
          |G (x,q)+(2*Real.pi)⁻¹*Real.log (dist x q)|≤C0) ∧
      ((3≤ m+1) → ∃ C0 : ℝ,0≤C0 ∧
        ∀ x∈closedBall a rho,∀ q∈closedBall a rho,x≠q →
          dist x q^((m+1)-2)*
            |G (x,q)-(1/((((m+1)-2 : ℕ) : ℝ)*PDE.Analysis.unitSphereArea (m+1)))/
              (Real.sqrt (metricPair g q (x-q) (x-q)))^((m+1)-2)|≤C0*dist x q) ∧
      ∀ j : ℕ,∃ C : ℝ,0≤C ∧
        ((m+1=2) → ∀ x∈closedBall a rho,∀ q∈closedBall a rho,x≠q →
          ∀ k : ℕ,0<k → k≤j → ‖iteratedFDeriv ℝ k G (x,q)‖≤C/dist x q^k) ∧
        ((3≤ m+1) → ∀ x∈closedBall a rho,∀ q∈closedBall a rho,x≠q →
          ∀ k≤j,‖iteratedFDeriv ℝ k G (x,q)‖≤C/dist x q^(((m+1)-2)+k)) := by
  obtain ⟨hGt,hSymt,hTt,_hSecond,hTofft⟩ :=
    native_metric_green_translation hn S g hg T hT hSym G hG hToff a
  let St := nativeTranslatedDomain S a
  let gt := nativeTranslatedMetric g a
  let Tt := nativeTranslatedProductDistribution S T a
  let Gt := nativeTranslatedGreen G a
  have hgt : SmoothMetric (St : Set E) gt := smoothMetric_nativeTranslated hg a
  have hzero : (0 : E)∈(St : Set E) := by
    change (0 : E)+a∈(S : Set E)
    simpa only [zero_add] using ha
  obtain ⟨rho,hrho,hRoom,hLog,hLeading,hAll⟩ :=
    nativeMetricGreen_local_singularity_and_leading_all_orders
      hn St gt hgt Tt hTt hSymt Gt hGt hTofft hzero
  have hBall (x : E) (hx : x∈closedBall a rho) :
      x-a∈closedBall (0 : E) rho := by
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx
  have hRoomA : closedBall a rho⊆(S : Set E) := by
    intro x hx
    have hh := hRoom (hBall x hx)
    change (x-a)+a∈(S : Set E) at hh
    simpa only [sub_add_cancel] using hh
  have hDelta (x q : E) : (x-a)-(q-a)=x-q := by abel
  have hDist (x q : E) : dist (x-a) (q-a)=dist x q := by
    rw [dist_eq_norm,dist_eq_norm,hDelta]
  have hNe (x q : E) (hxq : x≠q) : x-a≠q-a := by
    intro he
    have hh := congrArg (fun z : E => z+a) he
    exact hxq (by simpa only [sub_add_cancel] using hh)
  have hValue (x q : E) : Gt (x-a,q-a)=G (x,q) := by
    change G ((x-a)+a,(q-a)+a)=G (x,q)
    rw [sub_add_cancel,sub_add_cancel]
  have hMetric (x q : E) :
      metricPair gt (q-a) ((x-a)-(q-a)) ((x-a)-(q-a))=
        metricPair g q (x-q) (x-q) := by
    rw [hDelta]
    simp only [gt,nativeTranslatedMetric,metricPair,sub_add_cancel]
  have hJets (k : ℕ) (x q : E) :
      iteratedFDeriv ℝ k Gt (x-a,q-a)=iteratedFDeriv ℝ k G (x,q) := by
    simpa only [sub_add_cancel] using
      nativeTranslatedGreen_iteratedFDeriv G a k (x-a,q-a)
  refine ⟨rho,hrho,hRoomA,?_,?_,?_⟩
  · intro h2
    obtain ⟨C,hC,hBound⟩ := hLog h2
    refine ⟨C,hC,?_⟩
    intro x hx q hq hxq
    have hb := hBound (x-a) (hBall x hx) (q-a) (hBall q hq) (hNe x q hxq)
    rw [hValue,hDist] at hb
    exact hb
  · intro h3
    obtain ⟨C,hC,hBound⟩ := hLeading h3
    refine ⟨C,hC,?_⟩
    intro x hx q hq hxq
    have hb := hBound (x-a) (hBall x hx) (q-a) (hBall q hq) (hNe x q hxq)
    rw [hDist,hValue,hMetric] at hb
    exact hb
  · intro j
    obtain ⟨C,hC,h2Bounds,h3Bounds⟩ := hAll j
    refine ⟨C,hC,?_,?_⟩
    · intro h2 x hx q hq hxq k hk hkj
      have hb := h2Bounds h2 (x-a) (hBall x hx) (q-a) (hBall q hq)
        (hNe x q hxq) k hk hkj
      rw [hJets,hDist] at hb
      exact hb
    · intro h3 x hx q hq hxq k hkj
      have hb := h3Bounds h3 (x-a) (hBall x hx) (q-a) (hBall q hq)
        (hNe x q hxq) k hkj
      rw [hJets,hDist] at hb
      exact hb

end WeightedCalderon.DistributionRegularity
