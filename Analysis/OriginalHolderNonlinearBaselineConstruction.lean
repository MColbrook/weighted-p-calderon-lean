module
public import OriginalHolderNonlinearModel
public import OriginalHolderNonlinearResidualZero
public import ActualSmoothPositiveWeightCompactExtension
/-! Original weak data construct the actual smooth noncritical baseline,
its full prescribed-alpha Holder jets and genuine background powers, and
the literal nonlinear Banach residual is ZERO. No smooth baseline,
power, PDE or model certificate is a caller premise. This is the original
base-point stage of the IFT proof route, not yet the isomorphism / branch.
Codex AI; accepted original regularity and actual Holder calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped Topology ContDiff Gradient ENNReal
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem actual_original_holder_residual_zero
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (gamma psi : E → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma)
    (hpsi : ContDiff ℝ ∞ psi)
    (hWeak : IsWeakSolution D.carrier p gamma psi (gradient psi))
    (hNonzero : ∀ x∈closure (D.carrier : Set E),gradient psi x≠0)
    (a : ℝ) (coefficient : OriginalHolder1 D a) (f : OriginalHolder2 D a)
    (hCoefficient : ∀ x : closure (D.carrier : Set E),
      holderScalarValue _ coefficient.val.1 x=gamma x)
    (hValue : ∀ x : closure (D.carrier : Set E),
      holderScalarValue _ f.val.1 x=psi x)
    (inv0 pow0 pow1 : OriginalHolderScalar D a)
    (hPos : ∀ x : closure (D.carrier : Set E),
      0<∑ i : Fin (m+1),(holderScalarValue _ (f.val.2.1 i) x)^2)
    (hInv : ∀ x : closure (D.carrier : Set E),holderScalarValue _ inv0 x=
      (∑ i : Fin (m+1),(holderScalarValue _ (f.val.2.1 i) x)^2)⁻¹)
    (hPow0 : ∀ x : closure (D.carrier : Set E),holderScalarValue _ pow0 x=
      (∑ i : Fin (m+1),(holderScalarValue _ (f.val.2.1 i) x)^2)^((p-2)/2))
    (hPow1 : ∀ x : closure (D.carrier : Set E),holderScalarValue _ pow1 x=
      (∑ i : Fin (m+1),(holderScalarValue _ (f.val.2.1 i) x)^2)^((p-2)/2-1)) :
    originalHolderNonlinearMap D a p f inv0 pow0 pow1 (coefficient,0)=0 := by
  exact actual_original_holder_nonlinear_residual_eq_zero
    D p hp gamma psi hgamma hpsi hWeak hNonzero a coefficient f
    hCoefficient hValue inv0 pow0 pow1 hPos hInv hPow0 hPow1

theorem exists_original_holder_nonlinear_background
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (p : ℝ) (hp : 1 < p) (a : ℝ) (ha0 : 0<a) (ha1 : a<1)
    (gamma : E → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma)
    (fBoundary : E → ℝ) (hfBoundary : ContDiff ℝ ∞ fBoundary)
    (u : E → ℝ) (g : E → E)
    (hWeak : IsWeakSolution D.carrier p gamma u g)
    (hTrace : SameTrace D.carrier p u fBoundary g (gradient fBoundary))
    (hg : ContinuousOn g (closure (D.carrier : Set E)))
    (hNoncritical : ∀ x∈closure (D.carrier : Set E),g x≠0) :
    Nonempty (OriginalHolderNonlinearBackground D a p gamma fBoundary u g) := by
  classical
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let K : Set E := closure (D.carrier : Set E)
  have hK : IsCompact K := D.bounded.isCompact_closure
  have hR : ∀ x∈(D.carrier : Set E),(originalHolderClosureRetraction D x : E)=x :=
    fun x hx => originalHolderClosureRetraction_coe D hx
  obtain ⟨psi,O,Amodel,c,hpsi,hpsic,hBoundary,hGradient,hValueAE,hGradientAE,
      hpsiWeak,hpsiTrace,hO,hKO,hNonzero,hA,hMatch,hc,hEll,hGraph,hData⟩ :=
    exists_original_everywhere_noncritical_smooth_scalar_and_tensor
      D hn p hp gamma hgamma fBoundary hfBoundary u g hWeak hTrace hg hNoncritical
  obtain ⟨f,hfValue,hfGrad,hfHess⟩ := exists_actual_fullHolder2_of_smooth_scalar
    (D.carrier : Set E) D.carrier.isOpen hK (originalHolderClosureRetraction D)
      hR a ha0.le ha1.le psi hpsi
  have hfGradient (i : Fin (m+1)) (x : K) :
      holderScalarValue K (f.val.2.1 i) x=gradient psi x i :=
    (hfGrad i x).trans (PDE.gradient_apply_eq_partialDeriv psi x i).symm
  obtain ⟨V,hV,hKV,Gamma,hGamma,hGammac,hGammaEq⟩ :=
    actual_smooth_positive_weight_compact_extension D gamma hgamma
  obtain ⟨gammaJet,hgammaValue,hgammaGrad,hgammaHess⟩ :=
    exists_actual_fullHolder2_of_smooth_scalar
      (D.carrier : Set E) D.carrier.isOpen hK (originalHolderClosureRetraction D)
        hR a ha0.le ha1.le Gamma hGamma
  let coefficient : OriginalHolder1 D a :=
    ⟨(gammaJet.val.1,gammaJet.val.2.1),gammaJet.property.1⟩
  have hCoefficient (x : K) : holderScalarValue K coefficient.val.1 x=gamma x :=
    (hgammaValue x).trans (hGammaEq (hKV x.property))
  have hCoefficientGradient (i : Fin (m+1)) (x : K) :
      holderScalarValue K (coefficient.val.2 i) x=PDE.partialDeriv i gamma x := by
    have heq : Gamma=ᶠ[𝓝 (x:E)] gamma := by
      filter_upwards [hV.mem_nhds (hKV x.property)] with y hy
      exact hGammaEq hy
    exact (hgammaGrad i x).trans (congrArg
      (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) heq.fderiv_eq)
  have hGradSmooth : ContDiff ℝ ∞ (gradient psi) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hpsi.fderiv_right (m := ∞) (by simp))
  obtain ⟨g0,inv0,powers,hg0,hPos,hInv,hPowers⟩ :=
    exists_actual_holder_noncritical_background_powers K hK a ha0.le ha1.le
      (gradient psi) hGradSmooth (fun x hx => hNonzero x (hKO hx))
  have hg0Eq : g0=f.val.2.1 := by
    funext i
    apply holderScalar_value_injective K a
    funext x
    exact (hg0 i x).trans (hfGradient i x).symm
  rw [hg0Eq] at hPos hInv hPowers
  let pow0 := powers ((p-2)/2)
  let pow1 := powers ((p-2)/2-1)
  have hZero := actual_original_holder_residual_zero D p hp gamma psi hgamma hpsi
    hpsiWeak (fun x hx => hNonzero x (hKO hx)) a coefficient f hCoefficient hfValue
      inv0 pow0 pow1 hPos hInv (hPowers _) (hPowers _)
  exact ⟨{
    psi := psi
    smooth := hpsi
    compact := hpsic
    boundary := hBoundary
    actual_gradient := hGradient
    value_ae := hValueAE
    gradient_ae := hGradientAE
    original_weak := hpsiWeak
    original_trace := hpsiTrace
    scalar := f
    scalar_value := hfValue
    scalar_gradient := hfGradient
    scalar_hessian := hfHess
    coefficient := coefficient
    coefficient_value := hCoefficient
    coefficient_gradient := hCoefficientGradient
    reciprocal := inv0
    power0 := pow0
    power1 := pow1
    positive := hPos
    reciprocal_value := hInv
    power0_value := hPowers _
    power1_value := hPowers _
    residual_zero := hZero }⟩

end WeightedCalderon.HolderBanach
end
