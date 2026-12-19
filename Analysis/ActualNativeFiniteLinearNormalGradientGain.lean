module
public import ActualFiniteLinearNormalFluxScalar
public import ActualFiniteLinearNormalGradientReading
public import ActualNativeNormalClosedLowerBound

/-! Genuine finite LINEAR normal-side gradient gain from the ORIGINAL LOCAL
scalar/vector weak law, SAME H2 native state, actual lower-order gradient,
and REAL next-order tangent scalars. Actual native H1 flux/rows and its
C(r+1),alpha normal scalar are CONSTRUCTED. Native AE ellipticity and a
continuous actual diagonal reading derive the true CLOSED-face lower
bound, then smooth safe reciprocal algebra constructs an ambient next-order
gradient reading with the SAME exponent. No conormal/Hessian/diagonal/PDE
certificate input. This is the normal side; the tangential gain remains a
separate genuine analytic step. Codex AI;
attributed reviewed native calculus/reflection, Root closed-diagonal
readout and actual finite scalar calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))
local notation "Ω" => HalfSpace.upper (m+1)

theorem exists_actual_native_finite_linear_normal_gradient_gain
    (r : ℕ) (P : X) (hP : P (Fin.last m)=0) (R : ℝ) (hR : 0<R)
    (K : Set X) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hCoreK : closedBall P R∩{x | 0≤x (Fin.last m)}⊆K)
    (A : Fin (m+1) → Fin (m+1) → W^{1,∞}(Ω))
    (F : Fin (m+1) → H¹(Ω)) (U : W^{2,2}(Ω))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2))
    (q : DerivLp (m+1) 2 Ω)
    (hWeak : ∀ V : H10SpaceOn (m+1) Ω,
      (∀ᵐ x ∂domainMeasure (m+1) Ω,x∉ball P R → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=
        (∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)+⟪q,baseCoordCLM V⟫_ℝ)
    (aij : Fin (m+1) → Fin (m+1) → X → ℝ)
    (fi θ : Fin (m+1) → X → ℝ) (q0 w : X → ℝ) (G : X → X)
    (hA : ∀ i j,ContDiff ℝ (r+1) (aij i j))
    (hF : ∀ i,ContDiff ℝ (r+1) (fi i))
    (hq : ContDiff ℝ r q0) (hw : ContDiff ℝ 1 w) (hG : ContDiff ℝ r G)
    (hθ : ∀ t,t≠Fin.last m → ContDiff ℝ (r+1) (θ t))
    (hAB : ∀ i j,(wkpBaseCoordinateCLM (A i j) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (Ω∩ball P R)] aij i j)
    (hFB : ∀ i,(wkpBaseCoordinateCLM (F i) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (Ω∩ball P R)] fi i)
    (hUB : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) U) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (Ω∩ball P R)] w)
    (hQ : (q : X → ℝ)=ᵐ[domainMeasure (m+1) (Ω∩ball P R)] q0)
    (hGRead : EqOn G (gradient w) K)
    (hθRead : ∀ t,t≠Fin.last m → EqOn (θ t) (fun x => gradient w x t) K)
    (CA CF Cq CG Cθ α : ℝ≥0) (hα : 0<α) (hα1 : α<1)
    (hATop : ∀ i j,HolderOnWith CA α (iteratedFDeriv ℝ (r+1) (aij i j)) K)
    (hFTop : ∀ i,HolderOnWith CF α (iteratedFDeriv ℝ (r+1) (fi i)) K)
    (hqTop : HolderOnWith Cq α (iteratedFDeriv ℝ r q0) K)
    (hGTop : HolderOnWith CG α (iteratedFDeriv ℝ r G) K)
    (hθTop : ∀ t,t≠Fin.last m → HolderOnWith Cθ α
      (iteratedFDeriv ℝ (r+1) (θ t)) K)
    (c : ℝ) (hc : 0<c)
    (hEll : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (A i j)) c)
    (hAnnGlobal : (wkpBaseCoordinateCLM (A (Fin.last m) (Fin.last m)) : X → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] aij (Fin.last m) (Fin.last m)) :
    ∃ (Gnew : X → X) (Cnew : ℝ≥0),
      ContDiff ℝ (r+1) Gnew ∧ HolderOnWith Cnew α (iteratedFDeriv ℝ (r+1) Gnew)
        (closedBall P (R/32)∩{x | 0≤x (Fin.last m)}) ∧
      EqOn Gnew (gradient w) (closedBall P (R/32)∩{x | 0≤x (Fin.last m)}) := by
  obtain ⟨Z,CZ,M,hZ,hZc,hZS,hZTop,hZRead,hM,hZBounds⟩ :=
    exists_actual_finite_linear_normal_flux_scalar r P hP R hR K hK hConv hCoreK
      A F U hTrace q hWeak aij fi θ q0 w G hA hF hq hw hG hθ
      hAB hFB hUB hQ hGRead hθRead CA CF Cq CG Cθ α hα hα1
      hATop hFTop hqTop hGTop hθTop
  let Ks : Set X := closedBall P (R/32)∩{x | 0≤x (Fin.last m)}
  have hHalfClosed : IsClosed {x : X | 0≤x (Fin.last m)} :=
    isClosed_le continuous_const
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) (Fin.last m))
  have hKs : IsCompact Ks :=
    (isCompact_closedBall P (R/32)).of_isClosed_subset
      (isClosed_closedBall.inter hHalfClosed) inter_subset_left
  have hHalfConv : Convex ℝ {x : X | 0≤x (Fin.last m)} := by
    intro x hx y hy a b ha hb hab
    change 0≤(a • x+b • y) (Fin.last m)
    simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using
      add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hConvKs : Convex ℝ Ks := (convex_closedBall P (R/32)).inter hHalfConv
  have hKsK : Ks⊆K := by
    intro x hx
    apply hCoreK
    refine ⟨?_,hx.2⟩
    have hd : dist x P≤R/32 := hx.1
    change dist x P≤R
    linarith only [hd,hR]
  have hLower := actual_native_normal_lower_bound_on_closed_upper
    (fun i j => wkpBaseCoordinateCLM (A i j)) c hEll
      (aij (Fin.last m) (Fin.last m)) (hA (Fin.last m) (Fin.last m)).continuous hAnnGlobal
  exact exists_actual_finite_linear_normal_gradient_reading (r+1) (Fin.last m)
    Ks hKs hConvKs w aij fi θ Z hA hF hθ hZ CA CF Cθ CZ α hα1.le
      (fun i j => (hATop i j).mono hKsK) (fun i => (hFTop i).mono hKsK)
      (fun t ht => (hθTop t ht).mono hKsK) (fun x hx y hy => hZTop x y)
      c hc (fun x hx => hLower x hx.2)
      (fun t ht x hx => hθRead t ht (hKsK hx)) hZRead

end WeightedCalderon.CriticalRegularity
