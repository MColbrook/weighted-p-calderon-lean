module

public import ClampedRadialStructure

/-! A constructed smooth globally Lipschitz and strongly monotone extension.
For every real p>1 and positive closed annulus delta<=norm(z)<=N, one actual
map J is constructed which agrees with the literal p-flux AND its actual
Frechet derivative throughout that annulus. It has a proved positive
GLOBAL derivative/coercivity floor and true global Lipschitz constant.
The bounded integrated log clamp is used, not a cutoff that could destroy
monotonicity. This is a constitutive theorem, not a PDE regularity premise.
Author: Codex AI, retaining all pinned attribution
of the preceding actual scalar, radial and bilinear/mean-value proofs. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem clampedRadialFlux_fderiv_eq_on_strict_band (p : ℝ) (ell : ℝ → ℝ)
    (A a b : ℝ) (hid : EqOn ell id (Icc a b)) (z : E) (hz : z≠0)
    (hband : Real.log (‖z‖^2)∈Ioo a b) :
    fderiv ℝ (clampedRadialFlux p ell A) z=fluxDerivative p 1 z := by
  have hn : ‖z‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hlog : ContinuousAt (fun y : E ↦ Real.log (‖y‖^2)) z :=
    (continuous_norm.continuousAt.pow 2).log hn
  have heq : clampedRadialFlux p ell A =ᶠ[𝓝 z] flux p 1 := by
    filter_upwards [hlog.eventually (isOpen_Ioo.mem_nhds hband),
      (isClosed_singleton.isOpen_compl : IsOpen ({0} : Set E)ᶜ).mem_nhds hz] with y hy hny
    have hy0 : y≠0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hny
    exact clampedRadialFlux_eq_flux p ell A a b hid y hy0 ⟨hy.1.le,hy.2.le⟩
  rw [heq.fderiv_eq,fderiv_flux p 1 z hz]

 theorem exists_exact_smooth_strongly_monotone_flux (p : ℝ) (hp : 1<p)
    (δ N : ℝ) (hδ : 0<δ) (hδN : δ≤N) :
    ∃ (J : E → E) (K : NNReal) (μ : ℝ),0<μ ∧ ContDiff ℝ ∞ J ∧ J 0=0 ∧
      LipschitzWith K J ∧
      (∀ z v,μ*‖v‖^2≤⟪fderiv ℝ J z v,v⟫_ℝ) ∧
      (∀ z w,μ*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ) ∧
      ∀ z,δ≤‖z‖ → ‖z‖≤N → J z=flux p 1 z ∧ fderiv ℝ J z=fluxDerivative p 1 z := by
  let a := Real.log (δ^2)-1
  let b := Real.log (N^2)+1
  have hN : 0<N := hδ.trans_le hδN
  have hlogδN : Real.log (δ^2)≤Real.log (N^2) :=
    Real.log_le_log (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hδN 2)
  have hab : a≤b := by dsimp only [a,b];linarith
  obtain ⟨χ,ell,C,hC,hχ,hχc,hχ01,hell,hderiv,hid,hbound,hleft,hright⟩ :=
    exists_smooth_bounded_clamped_identity a b hab
  let A := a-1
  let J := clampedRadialFlux (E := E) p ell A
  let μ := clampedFluxLower p C
  let K := (clampedFluxUpper p C).toNNReal
  have hμ : 0<μ := clampedFluxLower_pos p hp C
  have hJ : ContDiff ℝ ∞ J := clampedRadialFlux_contDiff p ell hell A hleft
  have hD (z : E) : HasFDerivAt J (clampedRadialTensor p ell χ A z) z :=
    hasFDerivAt_clampedRadialFlux p ell χ A hderiv hleft z
  refine ⟨J,K,μ,hμ,hJ,?_,clampedRadialFlux_lipschitz p hp ell χ A C hbound hχ01 hderiv hleft,?_,
    clampedRadialFlux_strong_monotone p hp ell χ A C hbound hχ01 hderiv hleft,?_⟩
  · simp only [J,clampedRadialFlux,smul_zero]
  · intro z v
    rw [(hD z).fderiv,real_inner_comm]
    exact (clampedRadialTensor_global_bounds p hp ell χ A C hbound hχ01 z v).1
  · intro z hδz hzN
    have hz : z≠0 := norm_ne_zero_iff.mp (ne_of_gt (hδ.trans_le hδz))
    have hloglo : Real.log (δ^2)≤Real.log (‖z‖^2) :=
      Real.log_le_log (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hδz 2)
    have hloghi : Real.log (‖z‖^2)≤Real.log (N^2) :=
      Real.log_le_log (sq_pos_of_pos (norm_pos_iff.mpr hz)) (pow_le_pow_left₀ (norm_nonneg z) hzN 2)
    have hband : Real.log (‖z‖^2)∈Ioo a b := by
      dsimp only [a,b]
      exact ⟨by linarith,by linarith⟩
    exact ⟨clampedRadialFlux_eq_flux p ell A a b hid z hz ⟨hband.1.le,hband.2.le⟩,
      clampedRadialFlux_fderiv_eq_on_strict_band p ell A a b hid z hz hband⟩

end WeightedCalderon.Extension
