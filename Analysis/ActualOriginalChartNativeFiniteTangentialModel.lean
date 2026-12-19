module
public import ActualBootstrapChartFluxGeometry
public import ActualBootstrapChartFiniteHolderLinearData
public import ActualLocalNativeFiniteCompactModel
public import ActualClassicalChartTangentialEquation
public import ActualNativeChartInverseAETransport
public import ActualJointLinearFiniteHolderReadings
public import ActualSmoothShiftedChartSourceJoint
public import ActualFiniteOrderCoordinateJetHolder
/-! ORIGINAL retained-state construction of the finite native tangential
linear model. The SAME H2 chart and original weak/source fields derive
the actual H10 tangential state and local load. Actual finite gradient
regularity constructs the literal Ck coefficient/load fields, true
compact UE native matrices, finite force graphs and the SAME local weak
equation. No linear PDE, UE model, load graph or tangent regularity
certificate is supplied. Codex AI; attributed reviewed original
chart, actual finite calculus and native model constructions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem
open scoped NNReal ENNReal InnerProductSpace ContDiff Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 22000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)
local notation "Ω" => HalfSpace.upper (m+1)

theorem exists_actual_original_chart_native_finite_tangential_model
    (r : ℕ) (hrOrder : 0 < r) (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (w : X → ℝ)
    (hwEq : w=(fun y => s.η.toFun y*(F ((s.atlas.chart s.index).symm y)-
      f0 ((s.atlas.chart s.index).symm y))))
    (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ s.R/64)
    (a CG : ℝ≥0) (ha : 0 < a) (ha1 : a < 1)
    (Gh : X → X) (hGh : ContDiff ℝ r Gh)
    (hGH : HolderOnWith CG a (iteratedFDeriv ℝ r Gh)
      (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}))
    (hGEq : EqOn Gh (gradient w)
      (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}))
    (k : Fin (m+1)) (hk : k ≠ Fin.last m) :
    let E := s.atlas.chart s.index
    let P0 := E P
    ∃ (T : H¹₀(HalfSpace.upper (m+1))) (τ : ℝ)
      (A : Fin (m+1) → Fin (m+1) → X → ℝ)
      (L : Fin (m+1) → X → ℝ) (C : ℝ≥0),
      τ=ρ/8 ∧ 0 < τ ∧
      (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))=partialDerivCLM k s.W ∧
      (baseCoordCLM T : X → ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
        PDE.partialDeriv k w ∧
      ((∀ i j,ContDiff ℝ r (A i j) ∧
        HolderOnWith C a (iteratedFDeriv ℝ r (A i j))
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}) ∧
        EqOn (A i j) (fun y => fderiv ℝ
          (actualCenteredChartFlux (s.atlas.chart s.index) s.J (gradient f0))
          (y,gradient w y) (0,EuclideanSpace.single j 1) i)
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ i,ContDiff ℝ r (L i) ∧
        HolderOnWith C a (iteratedFDeriv ℝ r (L i))
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}) ∧
        EqOn (L i) (fun y => -fderiv ℝ
          (actualCenteredChartFlux (s.atlas.chart s.index) s.J (gradient f0))
          (y,gradient w y) (EuclideanSpace.single k 1,0) i-
          (if i=k then inverseChartJacobianWeight (s.atlas.chart s.index) y*
            actualClassicalShiftedSource s.J b f0
              ((s.atlas.chart s.index).symm y,gradient F ((s.atlas.chart s.index).symm y))
           else 0))
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)})) ∧
      ∀ y ∈ closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)},
        Matrix.PosDef (fun i j => A i j y)) ∧
    ∃ (c : ℝ) (g : Fin (m+1) → Fin (m+1) → X → ℝ)
      (q : Fin (m+1) → X → ℝ)
      (B : Fin (m+1) → Fin (m+1) → W^{r,∞}(Ω))
      (F : Fin (m+1) → W^{r,2}(Ω))
      (CLip : Fin (m+1) → Fin (m+1) → ℝ≥0) (O : Set X),
      0 < c ∧
      (∀ i j,ContDiff ℝ r (g i j)) ∧
      (∀ i j,HasCompactSupport (fun x => g i j x-(if i=j then c else 0))) ∧
      (∀ i,ContDiff ℝ r (q i)) ∧
      (∀ i,HasCompactSupport (q i)) ∧
      (∀ i j,LipschitzWith (CLip i j) (g i j)) ∧
      (∀ i j (β : DerivIndex (m+1) r),
        (wkpCoordinateCLM β (B i j) : X → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Ω]
          fun x => PDE.iteratedPartialDeriv β.toList (g i j) x) ∧
      (∀ i (β : DerivIndex (m+1) r),
        (wkpCoordinateCLM β (F i) : X → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Ω]
          fun x => PDE.iteratedPartialDeriv β.toList (q i) x) ∧
      (∀ i j,(wkpBaseCoordinateCLM (B i j) : X → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] g i j) ∧
      (∀ i,(wkpBaseCoordinateCLM (F i) : X → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] q i) ∧
      AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (B i j)) c ∧
      IsOpen O ∧ P0∈O ∧
      closedBall P0 (τ/4)∩{x | 0 ≤ x (Fin.last m)} ⊆ O ∧ O ⊆ ball P0 (τ/2) ∧
      (∀ i j,EqOn (g i j) (A i j)
        (closedBall P0 (τ/4)∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ i,EqOn (q i) (L i)
        (closedBall P0 (τ/4)∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ x∈closedBall P0 (τ/4)∩{x | 0 ≤ x (Fin.last m)},
        Matrix.PosDef (fun i j => g i j x)) ∧
      (∀ i j,HolderOnWith C a (iteratedFDeriv ℝ r (g i j))
        (closedBall P0 (τ/4)∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ i,HolderOnWith C a (iteratedFDeriv ℝ r (q i))
        (closedBall P0 (τ/4)∩{x | 0 ≤ x (Fin.last m)})) ∧
      ∀ V : H¹₀(Ω),
        (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,x∉O → baseCoordCLM V x=0) →
        variableCoeffForm
          (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (B i j))) T V=
        ∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ := by
  classical
  let E := s.atlas.chart s.index
  let P0 := E P
  let H := {x : X | 0 ≤ x (Fin.last m)}
  let K := closedBall P0 ρ∩H
  have hHalfClosed : IsClosed H :=
    isClosed_le continuous_const (EuclideanSpace.proj (Fin.last m)).continuous
  have hK : IsCompact K := (isCompact_closedBall P0 ρ).of_isClosed_subset
    (isClosed_closedBall.inter hHalfClosed) inter_subset_left
  have hKOld : K ⊆ s.K := by
    intro y hy
    apply s.halfwindow
    refine ⟨?_,?_⟩
    · simpa [H,PDE.Common.lastIndex,Fin.last] using hy.2
    · have hd : dist y P0 ≤ ρ := hy.1
      change dist y P0 < 4*s.R
      linarith only [hd,hρR,s.R_pos]
  have hKS : K ⊆ s.S := hKOld.trans s.K_subset
  have hKT : K ⊆ E.target := by
    intro y hy
    apply s.inner_support
    apply subset_tsupport s.χ.toFun
    change s.χ.toFun y ≠ 0
    rw [s.inner_one y (hKS hy)]
    exact one_ne_zero
  obtain ⟨A,L,C,hAP,hLP,hPos⟩ :=
    exists_actual_bootstrap_chart_finite_holder_linear_data r D p hp F f0 b hF hf0 hb
      U G P s w hwEq ρ hρ hρR a CG ha ha1 Gh hGh hGH hGEq k
  have hdGrad : ContDiff ℝ ∞ (gradient f0) :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
      (hf0.fderiv_right (m := ∞) (by simp))
  have hkNative : k ≠ PDE.Common.lastIndex (n := m+1) := by
    simpa [PDE.Common.lastIndex,Fin.last] using hk
  obtain ⟨w0,Ca,A0,T,L0,hw0Eq,hw0,_,_,_,hT,hTbase,_,hA,hEquation,hForcing⟩ :=
    exists_actual_classical_chart_tangential_linearized_equation
      s.atlas s.index s.chart_smooth s.inverse_smooth s.η s.χ
        s.outer_support s.inner_support s.actual_core s.V s.W s.chart_base s.chart_zero_trace
        k hkNative s.J (gradient f0) s.flux_smooth hdGrad s.q s.σ
        s.rows_original s.local_weak (fun x => F x-f0 x)
        (hF.sub (hf0.of_le (by simp))) s.base_original s.S s.S_open s.inner_one
  have hw0w : w0=w := hw0Eq.trans hwEq.symm
  simp only [hw0w] at hA hForcing hTbase
  have hArep (i j : Fin (m+1)) :
      ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),y∈K → A0 i j y=A i j y := by
    filter_upwards [hA i j] with y hy
    intro hyK
    exact (hy (hKS hyK)).trans ((hAP i j).2.2 hyK).symm
  have hUpper := (HalfSpace.isOpen_upper (m+1)).measurableSet
  have hTransport := actual_native_chart_inverse_target_ae_transport s.atlas s.index
    (s.σ : X → ℝ) (fun x => actualClassicalShiftedSource s.J b f0 (x,gradient F x))
      s.source_original
  have hLoadrep (i : Fin (m+1)) :
      ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),y∈K → L0 i y=L i y := by
    have hCond := (ae_restrict_iff' (hUpper.inter s.S_open.measurableSet)).mp (hForcing i)
    filter_upwards [ae_restrict_of_ae hCond,ae_restrict_mem hUpper,hTransport]
      with y hy hyU ht
    intro hyK
    have hOld := hy ⟨hyU,hKS hyK⟩
    rw [ht (hKT hyK)] at hOld
    have hVal : L0 i y=
        -fderiv ℝ (actualCenteredChartFlux E s.J (gradient f0))
          (y,gradient w y) (EuclideanSpace.single k 1,0) i-
          (if i=k then inverseChartJacobianWeight E y*
            actualClassicalShiftedSource s.J b f0 (E.symm y,gradient F (E.symm y))
           else 0) := by
      simpa only [inverseChartJacobianWeight] using hOld
    exact hVal.trans ((hLP i).2.2 hyK).symm
  let τ := ρ/8
  have hτ : 0 < τ := by dsimp only [τ];positivity
  have hBall : {x : X | 0 ≤ x (Fin.last m)}∩ball P0 (4*τ) ⊆ K := by
    intro x hx
    refine ⟨?_,hx.1⟩
    have hd : dist x P0 < 4*τ := hx.2
    change dist x P0 ≤ ρ
    dsimp only [τ] at hd
    linarith only [hd,hρ]
  have hP0 : P0 (Fin.last m)=0 := by
    have h := s.chart_point_boundary
    change P0 (PDE.Common.lastIndex (n := m+1))=0 at h
    simpa [PDE.Common.lastIndex,Fin.last] using h
  have hModel :=
    exists_actual_local_native_finite_compact_divergence_model hrOrder P0 hP0 hτ K s.S hK hBall hKS
      A (fun i j => (hAP i j).1) hPos L (fun i => (hLP i).1) C C a
        (fun i j => (hAP i j).2.1) (fun i => (hLP i).2.1)
        A0 L0 hArep hLoadrep T (fun V _ => hEquation V)
  exact ⟨T,τ,A,L,C,rfl,hτ,hT,hTbase,⟨hAP,hLP,hPos⟩,hModel⟩

end WeightedCalderon.CriticalRegularity
