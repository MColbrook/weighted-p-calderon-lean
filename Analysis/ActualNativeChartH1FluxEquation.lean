module
public import ActualNativeChartH2FluxIdentification
public import ActualNativeCenteredChartFluxChain
public import ActualLocalChartFluxTransport
/-! Constructed H1 chart flux and true local chart weak equation from the
ORIGINAL physical local equation. Native H10 cutoff support, Piola transport,
the SAME H2 graph and the actual determinant-weighted source are retained.
No chart PDE, differentiated equation or derivative trace is supplied.
PDEAtlas Apache-2.0 and project actual transport/chain proofs reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem exists_actual_native_chart_H1_flux_local_equation {n : ℕ} [Fact (0<n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (hE : ContDiff ℝ ∞ (fun x => hΩ.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (hΩ.chart a).symm y))
    (η χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hχ : tsupport χ.toFun ⊆ (hΩ.chart a).target)
    (hCore : ∀ y ∈ tsupport χ.toFun,η.toFun =ᶠ[𝓝 y] 1)
    (u : Wkp0SpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : (W.val (baseIndex n 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => η.toFun y*baseCoordCLM u ((hΩ.chart a).symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) (hg : ContDiff ℝ ∞ g)
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω)
    (hq : ∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i u x)+g x)-J (g x)=
        WithLp.toLp 2 (fun i => q i x))
    (hWeak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ (hΩ.chart a).source → baseCoordCLM v x=0) →
      (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hKO : K ⊆ (hΩ.chart a).target ×ˢ Set.univ)
    (hRange : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →
      (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) y) ∈ K)
    (S : Set (EuclideanSpace ℝ (Fin n))) (hχone : ∀ y ∈ S,χ.toFun y=1) :
    ∃ (Q : Fin n → WkpSpaceOn n 1 2 (HalfSpace.upper n))
      (F : DerivLp n 2 (HalfSpace.upper n)),
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun → ∀ i,
        wkpBaseCoordinateCLM (Q i) y=actualCenteredChartFlux (hΩ.chart a) J g
          (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) y) i) ∧
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun → ∀ i k,
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) y=
          fderiv ℝ (actualCenteredChartFlux (hΩ.chart a) J g)
            (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) y)
            (EuclideanSpace.single k 1,wkpGradientCLM (partialDerivCLM k W) y) i) ∧
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (hΩ.chart a).target →
        F y=|(fderiv ℝ (fun z => (hΩ.chart a).symm z) y).det| * f ((hΩ.chart a).symm y)) ∧
      ∀ v : Wkp0SpaceOn n 1 2 (HalfSpace.upper n),
        (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∉ S → baseCoordCLM v y=0) →
        (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪F,baseCoordCLM v⟫_ℝ := by
  let H : Opens (EuclideanSpace ℝ (Fin n)) := ⟨HalfSpace.upper n,HalfSpace.isOpen_upper n⟩
  obtain ⟨Q,hQ,hDQ⟩ := exists_actual_native_H1_centered_chart_flux_on_compact_range
    (Ω := H) (hΩ.chart a) hE hEi J g hJ hg W (tsupport χ.toFun) K hK hKO hRange
  obtain ⟨C,_,hLoad⟩ := PDE.Elliptic.Regularity.Boundary.exists_chartLoad_extension hΩ a
  obtain ⟨F,_,hF⟩ := hLoad f
  have hPiola := actual_native_chart_H2_centered_flux_eq_physical_Piola_on_core
    hΩ a η hη u W hW J g q hq hCore
  have hQPiola : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →
      ∀ i,wkpBaseCoordinateCLM (Q i) y =
        piolaTransform (hΩ.chart a) (fun x => WithLp.toLp 2 (fun j => q j x)) y i := by
    filter_upwards [hQ,hPiola] with y hy hp
    intro hs i
    exact (hy hs i).trans (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) (hp hs))
  have hCut (v : Wkp0SpaceOn n 1 2 (HalfSpace.upper n)) :
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),
        derivCoordCLM i (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫_ℝ) =
      ⟪F,baseCoordCLM (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫_ℝ :=
    PDE.Elliptic.Regularity.Boundary.actual_local_weakFlux_chartPullback_cutoff_identity
      hΩ a q f hWeak χ hχ (fun i => wkpBaseCoordinateCLM (Q i)) F hQPiola
      (hF.mono fun y hy hs => hy (hχ hs)) v
  refine ⟨Q,F,hQ,hDQ,hF,?_⟩
  intro v hSupport
  have hFix : cutoffH10 (HalfSpace.isOpen_upper n) χ v=v := by
    apply cutoffH10_eq_self_of_base_ae
    filter_upwards [hSupport] with y hy
    by_cases hs : y ∈ S
    · rw [hχone y hs,one_mul]
    · rw [hy hs,mul_zero]
  simpa only [hFix] using! hCut v

end WeightedCalderon.CriticalRegularity
