module
public import ActualSpatialFluxDivergenceParameterDerivative
public import SmoothFlux
/-! The literal spatial weighted p-flux has its actual parameter
linearization div(gamma DJ(G) W) at EVERY nonzero background vector.
A genuine smooth flux extension is constructed locally and removed by
actual derivative germs. No third spatial derivative, differentiated
equation, global noncriticality or regularization certificate is assumed.
Codex AI; accepted actual flux derivative / smooth regularization reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_parameter_derivative_of_weighted_pflux_divergence {n : ℕ}
    (p : ℝ) (gamma : EuclideanSpace ℝ (Fin n) → ℝ)
    (G W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (hgamma : DifferentiableAt ℝ gamma x)
    (hG : DifferentiableAt ℝ G x) (hW : DifferentiableAt ℝ W x)
    (hNonzero : G x≠0) :
    HasDerivAt
      (fun t : ℝ => PDE.divergence
        (fun y => flux p (gamma y) (G y+t • W y)) x)
      (PDE.divergence (fun y => fluxDerivative p (gamma y) (G y) (W y)) x) 0 := by
  have hLocality (F H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (hEq : F=ᶠ[𝓝 x] H) : PDE.divergence F x=PDE.divergence H x := by
    apply Finset.sum_congr rfl
    intro i hi
    have hCoord : (fun y => F y i)=ᶠ[𝓝 x] (fun y => H y i) :=
      hEq.mono (fun y hy => congrArg (fun v => v i) hy)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      L (EuclideanSpace.single i 1)) hCoord.fderiv_eq
  let c : ℝ := ‖G x‖/2
  have hc : 0<c := by dsimp [c]; exact half_pos (norm_pos_iff.mpr hNonzero)
  have hcx : c<‖G x‖ := by dsimp [c]; linarith [norm_pos_iff.mpr hNonzero]
  obtain ⟨J,hJ,hAgree,hDAgree⟩ :=
    WeightedCalderon.Approximation.exists_smooth_flux_regularization (E := EuclideanSpace ℝ (Fin n)) p c hc
  have hJDerivative := actual_parameter_derivative_of_spatial_flux_divergence
    J (hJ.of_le (by simp)) gamma G W x hgamma hG hW
  have hNearG : ∀ᶠ y in 𝓝 x,c<‖G y‖ :=
    hG.continuousAt.norm.eventually (isOpen_Ioi.mem_nhds hcx)
  have hOutput : PDE.divergence
      (fun y => gamma y • (fderiv ℝ J (G y) (W y))) x =
      PDE.divergence (fun y => fluxDerivative p (gamma y) (G y) (W y)) x := by
    apply hLocality
    filter_upwards [hNearG] with y hy
    rw [hDAgree (G y) hy]
    exact (NonlinearRegularity.fluxDerivative_weight p (gamma y) (G y) (W y)).symm
  rw [hOutput] at hJDerivative
  have hParamContinuous : ContinuousAt
      (fun t : ℝ => ‖G x+t • W x‖) 0 := by fun_prop
  have hNearT : ∀ᶠ t : ℝ in 𝓝 0,c<‖G x+t • W x‖ := by
    apply hParamContinuous.eventually
    simpa only [zero_smul,add_zero] using! isOpen_Ioi.mem_nhds hcx
  have hInput : (fun t : ℝ => PDE.divergence
      (fun y => flux p (gamma y) (G y+t • W y)) x) =ᶠ[𝓝 0]
      (fun t : ℝ => PDE.divergence (fun y => gamma y • J (G y+t • W y)) x) := by
    filter_upwards [hNearT] with t ht
    apply hLocality
    have hSpaceContinuous : ContinuousAt (fun y => ‖G y+t • W y‖) x :=
      (hG.continuousAt.add (hW.continuousAt.const_smul t)).norm
    have hNearY : ∀ᶠ y in 𝓝 x,c<‖G y+t • W y‖ :=
      hSpaceContinuous.eventually (isOpen_Ioi.mem_nhds ht)
    filter_upwards [hNearY] with y hy
    rw [hAgree (G y+t • W y) hy.le]
    simp only [flux,one_mul,smul_smul]
  exact hJDerivative.congr_of_eventuallyEq hInput

end WeightedCalderon.HolderBanach
end
