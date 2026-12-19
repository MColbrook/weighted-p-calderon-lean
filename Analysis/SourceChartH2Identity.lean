module

public import CappedNativeChartH2
public import ChartAffineStateIdentity

/-! True source chart H2 piece equals the ACTUAL localized pullback.
The original smooth native datum value supplies the literal scalar
zero-trace difference. Genuine inverse-chart QMP transports this AE
identity. The true halfspace pullback representative, including its
physical zero-extension indicator, is proved to be the original cutoff
affine scalar; the indicator disappears only at actual interior inverse
points where the cutoff can be nonzero. Native weak uniqueness then
proves equality of the entire lower graph. The original source H2
constructor discharges existence, retaining its original-weight weak
equation, ANY already chosen state and all tangential H10 conclusions.
No pullback, H2, derivative or boundary representative certificate is
supplied. Reuse attributed actual source H2/QMP/weak graph proofs.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem native_affine_chart_H2_lower_eq_actual_pullback {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (U G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hξ : tsupport ξ.toFun ⊆ (A.chart a).target)
    (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[SobolevSpace.domainMeasure n (HalfSpace.upper n)]
        fun y => ξ.toFun y*(wkpBaseCoordinateCLM U ((A.chart a).symm y)-f0 ((A.chart a).symm y))) :
    lowerOrderCLM (by omega : 1 ≤ 2) W=
      (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
        (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
        (A.chart_mem_iff_upper a) ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn n Ω) :
          WkpSpaceOn n 1 2 (HalfSpace.upper n)) := by
  let u : H10SpaceOn n Ω := ⟨U-G,htrace⟩
  have hbase : (baseCoordCLM u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] fun x => wkpBaseCoordinateCLM U x-f0 x := by
    change (wkpBaseCoordinateCLM (U-G) : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[_] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM U) (wkpBaseCoordinateCLM G),hG]
      with x hx hg
    change (wkpBaseCoordinateCLM U-wkpBaseCoordinateCLM G) x=
      wkpBaseCoordinateCLM U x-wkpBaseCoordinateCLM G x at hx
    exact hx.trans (congrArg (fun t : ℝ => wkpBaseCoordinateCLM U x-t) hg)
  have hinv := actual_inverse_chart_source_predicate_ae A a _ hbase
  have hp := localizedHalfSpacePullbackCLM_base_ae A.isOpen.measurableSet
    (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
      (A.chart_mem_iff_upper a) ξ hξ u
  apply WkpSpaceOn.ext_of_base_ae (HalfSpace.isOpen_upper n)
  filter_upwards [hW,hp,hinv,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hw hpy hi hy
  change wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y=_
  rw [hw]
  have htarget : y ∈ (A.chart a).target → (A.chart a).symm y ∈ Ω := by
    intro ht
    apply ((A.chart_mem_iff_upper a) _ ((A.chart a).map_target ht)).mpr
    simpa only [(A.chart a).right_inv ht] using hy
  change ξ.toFun y*(wkpBaseCoordinateCLM U ((A.chart a).symm y)-f0 ((A.chart a).symm y))=
    baseCoordCLM (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
      (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
      (A.chart_mem_iff_upper a) ξ hξ u) y
  rw [hpy]
  by_cases hz : ξ.toFun y=0
  · simp only [hz,zero_mul]
  · have ht := hξ (subset_tsupport ξ.toFun hz)
    rw [indicator_of_mem (htarget ht),hi ht]

theorem exists_actual_original_weight_capped_chart_H2_lower_identity {n : ℕ} [Fact (0 < n)]
    (D : SmoothBoundedDomain n)
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n (D.carrier : Set (Space n)))
    (a : Fin A.N) (hE : ContDiff ℝ 2 (fun x => A.chart a x))
    (hEi : ContDiff ℝ 2 (fun y => (A.chart a).symm y))
    (ξ : _root_.TestFunction (⊤ : Opens (Space n)) ℝ ⊤)
    (hξ : tsupport ξ.toFun ⊆ (A.chart a).target)
    (hξbound : ∀ y ∈ HalfSpace.upper n,|ξ.toFun y|≤1)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (G U : WkpSpaceOn n 1 2 (D.carrier : Set (Space n)))
    (hG : (wkpBaseCoordinateCLM G : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space n))))
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
      Integrable (nativeCappedFluxPair p γ ε L U v) (SobolevSpace.domainMeasure n (D.carrier : Set (Space n))) ∧
        (∫ x,nativeCappedFluxPair p γ ε L U v x ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)))=0) :
    ∃ W : WkpSpaceOn n 2 2 (HalfSpace.upper n),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈ wkp0SubmoduleOn ∧
      lowerOrderCLM (by omega : 1 ≤ 2) W=
        (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
          (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
          (A.chart_mem_iff_upper a) ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn n (D.carrier : Set (Space n))) :
            WkpSpaceOn n 1 2 (HalfSpace.upper n)) ∧
      ∀ k : Fin n,k ≠ PDE.Common.lastIndex (n := n) → partialDerivCLM k W ∈ wkp0SubmoduleOn := by
  obtain ⟨W,hWtrace,hWbase,hWtan⟩ :=
    exists_actual_original_weight_capped_shifted_chart_H2 D A a hE hEi ξ hξ hξbound
      p ε L hp hε hL γ hγ f0 hf0 G U hG htrace hweak
  exact ⟨W,hWtrace,native_affine_chart_H2_lower_eq_actual_pullback A a f0 U G hG htrace ξ hξ W hWbase,hWtan⟩

end WeightedCalderon.CriticalRegularity
