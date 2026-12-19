module
public import ActualH10LocalFiniteHigherState
public import ActualLocalFiniteTangentialDataFactory
public import ActualFiniteDataGradientInduction
/-! Genuine finite linear boundary gain from the ORIGINAL H10 state.
At order k=r+1>=1, only the KNOWN lower Ck scalar reading is supplied.
Actual cutoffs construct its lower native graph; localized principal
regularity constructs the next graph and retains the ORIGINAL LOCAL
equation. The actual higher flux constructs the normalized scalar load,
then the proved finite induction constructs the NEXT gradient reading.
No higher unknown graph, global original law, tangent/conormal/Hessian
or desired next regularity certificate is supplied. The actual global
coercive coefficient model, Lipschitz readings and normal compact
perturbation are explicit coefficient data constructed upstream.
Codex AI; attributed actual cutoff/state/native principal, higher flux,
commutator, finite scalar reflection and native normal proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_local_finite_linear_boundary_gain
    (r : ℕ)
    (A : Fin (m+1) → Fin (m+1) → W^{r+1,∞}(HalfSpace.upper (m+1)))
    (aij : Fin (m+1) → Fin (m+1) → X → ℝ)
    (Lij : Fin (m+1) → Fin (m+1) → NNReal)
    (hLip : ∀ i j,LipschitzWith (Lij i j) (aij i j))
    (hABaseGlobal : ∀ i j,(wkpBaseCoordinateCLM (A i j) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] aij i j)
    (c : ℝ) (hc : 0<c)
    (hEll : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (A i j)) c)
    (cnormal : ℝ)
    (hNormalCompact : HasCompactSupport (fun x =>
      aij (Fin.last m) (Fin.last m) x-cnormal))
    (F : Fin (m+1) → W^{r+1,2}(HalfSpace.upper (m+1)))
    (fi : Fin (m+1) → X → ℝ)
    (U : H¹₀(HalfSpace.upper (m+1)))
    (O K : Set X) (hO : IsOpen O) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKO : K⊆O)
    (θ : X → ℝ)
    (hCoeff : ∀ i j,ContDiff ℝ (r+1) (aij i j))
    (hLoad : ∀ i,ContDiff ℝ (r+1) (fi i))
    (hθ : ContDiff ℝ (r+1) θ)
    (hFBase : ∀ i,(wkpBaseCoordinateCLM (F i) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩O)] fi i)
    (hUBase : (baseCoordCLM U : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩O)] θ)
    (hLocal : ∀ V : H¹₀(HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉O → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        U V=∑ i,inner ℝ (wkpBaseCoordinateCLM (F i)) (derivCoordCLM i V))
    (CA CF Cθ β : NNReal) (hβ : 0<β) (hβ1 : β<1)
    (hATop : ∀ i j,HolderOnWith CA β (iteratedFDeriv ℝ (r+1) (aij i j)) K)
    (hFTop : ∀ i,HolderOnWith CF β (iteratedFDeriv ℝ (r+1) (fi i)) K)
    (hθTop : HolderOnWith Cθ β (iteratedFDeriv ℝ (r+1) θ) K)
    (P : X) (hP : P (Fin.last m)=0)
    {R : ℝ} (hR : 0<R) (hBall : nativeClosedUpperBall P (4*R)⊆K)
    (hPos : ∀ x∈K,Matrix.PosDef (fun i j => aij i j x)) :
    ∃ (s : ℝ) (b C : NNReal) (G : X → X),
      0<s ∧ s≤R/128 ∧ 0<b ∧ b<1 ∧ b≤β ∧
      ContDiff ℝ (r+1) G ∧
      HolderOnWith C b (iteratedFDeriv ℝ (r+1) G)
        (closedBall P s∩{x | 0≤x (Fin.last m)}) ∧
      EqOn G (gradient θ) (closedBall P s∩{x | 0≤x (Fin.last m)}) := by
  obtain ⟨V,W,hV,hKV,hVO,hTrace,hWRead,hWeakW,hKnown⟩ :=
    exists_actual_H10_local_finite_higher_state
      r A aij Lij hLip hABaseGlobal c hc hEll
      (hCoeff (Fin.last m) (Fin.last m)) cnormal hNormalCompact
      F U O K hO hK hKO θ hθ hUBase hLocal
  have hSmall : HalfSpace.upper (m+1)∩V⊆HalfSpace.upper (m+1)∩O :=
    fun _ hx => ⟨hx.1,hVO hx.2⟩
  have hμ := domainMeasure_le (n := m+1) hSmall
  have hμUpper : domainMeasure (m+1) (HalfSpace.upper (m+1)∩V)≤
      domainMeasure (m+1) (HalfSpace.upper (m+1)) :=
    domainMeasure_le inter_subset_left
  obtain ⟨d,hAd,hFd,hUd,hCoeffd,hLoadd,hValued,hScalard⟩ :=
    exists_actual_local_finite_tangential_data
      r V K hV β A F W hTrace hWeakW aij fi θ hCoeff hLoad hθ
      CA CF Cθ hATop hFTop hθTop
      (fun i j => (hABaseGlobal i j).filter_mono (ae_mono hμUpper))
      (fun i => (hFBase i).filter_mono (ae_mono hμ)) hWRead
  have hPosD : ∀ x∈K,Matrix.PosDef (fun i j => d.coeff i j x) := by
    rw [hCoeffd]
    exact hPos
  have hEllD : AEUniformlyElliptic
      (fun i j => wkpBaseCoordinateCLM (d.A i j)) c := by
    rw [hAd]
    exact hEll
  have hAnnD : (wkpBaseCoordinateCLM (d.A (Fin.last m) (Fin.last m)) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        d.coeff (Fin.last m) (Fin.last m) := by
    rw [hAd,hCoeffd]
    exact hABaseGlobal _ _
  obtain ⟨s,b,C,G,hs,hsR,hb,hb1,hba,hG,hTop,hRead⟩ :=
    exists_actual_finite_data_gradient_gain
      r hV hK hConv hKV hβ hβ1 d P hP hR hBall hPosD c hc hEllD hAnnD
  refine ⟨s,b,C,G,hs,hsR,hb,hb1,hba,hG,hTop,?_⟩
  simpa only [hValued] using hRead

end WeightedCalderon.CriticalRegularity
