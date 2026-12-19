module
public import OriginalHolderNonlinearModel
public import ActualSmoothPositiveWeightReadings
public import FullHolderTrueSpatialDivergenceReading
public import FullHolderDirichletJetPairReadings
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
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem actual_original_holder_nonlinear_residual_eq_zero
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
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hR : ∀ x∈(D.carrier : Set E),(originalHolderClosureRetraction D x : E)=x :=
    fun x hx => originalHolderClosureRetraction_coe D hx
  have hNorm : ‖holderNormalizedSquaredLength (closure (D.carrier : Set E)) (m+1) a f.val.2.1 inv0 f.val.2.1‖ < 1 := by
    simpa only [holderNormalizedSquaredLength_self,norm_zero] using (zero_lt_one : (0:ℝ)<1)
  have hCoefficientRead : EqOn gamma
      (fun y => holderScalarValue (closure (D.carrier : Set E)) coefficient.val.1 (originalHolderClosureRetraction D y))
      (D.carrier : Set E) := by
    intro y hy
    have h := hCoefficient (originalHolderClosureRetraction D y)
    rw [hR y hy] at h
    exact h.symm
  have hPsiRead : EqOn psi
      (fun y => holderScalarValue (closure (D.carrier : Set E)) f.val.1 (originalHolderClosureRetraction D y))
      (D.carrier : Set E) := by
    intro y hy
    have h := hValue (originalHolderClosureRetraction D y)
    rw [hR y hy] at h
    exact h.symm
  have hActual := actual_spatial_divergence_of_true_holder_jet
    (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen
    a p coefficient f f.val.2.1 inv0 pow0 pow1 hPos hInv hPow0 hPow1
    gamma psi (hpsi.of_le (by simp)) hCoefficientRead hPsiRead hNorm
  have hClassical := hWeak.classical_flux_divergence_on_smooth_window
    D (D.carrier : Set E) D.carrier.isOpen
    (actual_smooth_positive_weight_contDiffOn_domain D.carrier gamma hgamma) hpsi.contDiffOn
    (fun x hx => hNonzero x (subset_closure hx))
  refine holderScalar_eq_zero_of_interior_reading (D.carrier : Set E)
    (originalHolderClosureRetraction D) hR a
    (originalHolderNonlinearMap D a p f inv0 pow0 pow1 (coefficient,0)) ?_
  intro x hx
  have hMap := congrArg (fun Q : HolderScalar (closure (D.carrier : Set E)) a =>
      holderScalarValue (closure (D.carrier : Set E)) Q (originalHolderClosureRetraction D x))
    (holderNonlinearDirichletMap_apply_background
      (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
      {y | (y : E)∈frontier (D.carrier : Set E)} p f inv0 pow0 pow1 coefficient)
  exact hMap.trans ((hActual x hx).trans (hClassical x ⟨hx,hx⟩))

end WeightedCalderon.HolderBanach
end
