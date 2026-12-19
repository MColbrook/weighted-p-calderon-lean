module

public import LocalWeakGradient
public import SupportedGaussGreen

/-! Actual weak weighted p-Laplace solutions have the literal classical
flux divergence on every smooth noncritical window. True compact tests
have zero trace by their constant approximating sequence. Local weak
derivative uniqueness identifies the actual gradient before any classical
PDE or Gauss--Green use. Consequently the actual DN pairing against a
supported smooth extension is the intrinsic original normal-flux integral.
No pointwise normal-flux law or classical PDE is an assumed certificate.
Author: Codex AI. Reuses the attributed classical
fundamental lemma, genuine weak/Sobolev definitions, and proved local
Gauss--Green identity from the pinned PDEAtlas ports. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology Gradient ENNReal

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem IsWeakSolution.compact_test_flux_eq_zero
    {n : ℕ} (D : SmoothBoundedDomain n) {p : ℝ} {γ u : Space n → ℝ}
    {g : Space n → Space n} (hu : IsWeakSolution D.carrier p γ u g)
    (φ : SmoothTest D.carrier) :
    (∫ x : Space n, ⟪flux p (γ x) (g x),gradient (φ : Space n → ℝ) x⟫_ℝ) = 0 := by
  have hm := Nonlinear.memW1p_of_smooth_near_closure D p ⊤ (subset_univ _)
    (φ : Space n → ℝ) φ.contDiff.contDiffOn
  have hz : HasZeroTrace D.carrier p (φ : Space n → ℝ) (gradient (φ : Space n → ℝ)) := by
    refine ⟨fun _ ↦ φ,?_,?_⟩ <;>
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ENNReal)) atTop (𝓝 0))
  have heq := (hu.2.2 _ _ hm hz).2
  have hformula (x : Space n) :
      fluxPairDensity p γ g (gradient (φ : Space n → ℝ)) x =
        ⟪flux p (γ x) (g x),gradient (φ : Space n → ℝ) x⟫_ℝ := by
    simp only [fluxPairDensity,flux,real_inner_smul_left]
  simp_rw [hformula] at heq
  have hid : (∫ x, ⟪flux p (γ x) (g x),gradient (φ : Space n → ℝ) x⟫_ℝ
      ∂domainMeasure D.carrier) =
      ∫ x : Space n, ⟪flux p (γ x) (g x),gradient (φ : Space n → ℝ) x⟫_ℝ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hout : x ∉ tsupport (φ : Space n → ℝ) :=
      fun ht ↦ hx (φ.tsupport_subset ht)
    rw [real_inner_comm,inner_gradient_left,fderiv_of_notMem_tsupport ℝ hout,zero_apply]
  exact hid.symm.trans heq

 theorem IsWeakSolution.classical_flux_divergence_on_smooth_window
    {n : ℕ} (D : SmoothBoundedDomain n) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {γ u : Space n → ℝ} {g : Space n → Space n}
    (hu : IsWeakSolution D.carrier p γ u g)
    (U : Set (Space n)) (hU : IsOpen U)
    (hγU : ContDiffOn ℝ ∞ γ U) (huU : ContDiffOn ℝ ∞ u U)
    (hne : ∀ x ∈ U, gradient u x ≠ 0) :
    ∀ x ∈ (D.carrier : Set (Space n)) ∩ U,
      PDE.divergence (fun y ↦ flux p (γ y) (gradient u y)) x = 0 := by
  let R : TopologicalSpace.Opens (Space n) :=
    ⟨(D.carrier : Set (Space n)) ∩ U,D.carrier.isOpen.inter hU⟩
  let F : Space n → Space n := fun x ↦ flux p (γ x) (gradient u x)
  have hF := Nonlinear.weighted_flux_contDiffOn_of_smooth_noncritical
    U hU p γ u hγU huU hne
  have hg := hu.2.1.gradient_eq_classical_on_smooth_window U hU huU
  have hgvol : ∀ᵐ x ∂volume, x ∈ D.carrier → x ∈ U → g x = gradient u x :=
    (ae_restrict_iff' D.carrier.isOpen.measurableSet).mp hg
  have htest (φ : SmoothTest R) :
      (∫ x : Space n, ⟪F x,gradient (φ : Space n → ℝ) x⟫_ℝ) = 0 := by
    let ψ : SmoothTest D.carrier :=
      ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans inter_subset_left⟩
    have heq := hu.compact_test_flux_eq_zero D ψ
    calc
      _ = ∫ x : Space n, ⟪flux p (γ x) (g x),gradient (φ : Space n → ℝ) x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [hgvol] with x hx
        by_cases hxR : x ∈ (R : Set (Space n))
        · rw [hx hxR.1 hxR.2]
        · have hout : x ∉ tsupport (φ : Space n → ℝ) :=
            fun ht ↦ hxR (φ.tsupport_subset ht)
          have hz : gradient (φ : Space n → ℝ) x = 0 := by
            change (InnerProductSpace.toDual ℝ (Space n)).symm
              (fderiv ℝ (φ : Space n → ℝ) x) = 0
            rw [fderiv_of_notMem_tsupport ℝ hout,map_zero]
          rw [hz,inner_zero_right,inner_zero_right]
      _ = 0 := heq
  have hw := Nonlinear.hasZeroWeakDivergenceOn_of_continuousOn_inner_tests R F
    (hF.continuousOn.mono inter_subset_right) htest
  have hFc (i : Fin n) : ContDiffOn ℝ 1 (fun x ↦ F x i) (R : Set (Space n)) :=
    (((EuclideanSpace.proj i).contDiff.comp_contDiffOn hF).of_le (by simp)).mono
      inter_subset_right
  exact Nonlinear.classical_component_divergence_eq_zero_of_weak
    (R : Set (Space n)) R.isOpen (fun i x ↦ F x i) hFc hw

 theorem IsWeakSolution.dnPairing_eq_supported_boundaryFlux
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {γ u : Space (m+1) → ℝ}
    {g : Space (m+1) → Space (m+1)} (hu : IsWeakSolution D.carrier p γ u g)
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (hγU : ContDiffOn ℝ ∞ γ U) (huU : ContDiffOn ℝ ∞ u U)
    (hne : ∀ x ∈ U, gradient u x ≠ 0)
    (H : Space (m+1) → ℝ) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (hHU : tsupport H ⊆ U) :
    letI := D.geometricAtlas
    Integrable (fun x ↦ H x * SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
        (fun y ↦ flux p (γ y) (gradient u y)) x)
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
      dnPairing D.carrier p γ g (gradient H) =
        ∫ x, H x * SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
          (fun y ↦ flux p (γ y) (gradient u y)) x
          ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  letI := D.geometricAtlas
  obtain ⟨_,hi,hgreen⟩ := ConductivityMetric.supported_local_gaussGreen D U hU
    (fun x ↦ flux p (γ x) (gradient u x))
    (Nonlinear.weighted_flux_contDiffOn_of_smooth_noncritical U hU p γ u hγU huU hne)
    H hH hHc hHU (hu.classical_flux_divergence_on_smooth_window D U hU hγU huU hne)
  refine ⟨hi,?_⟩
  have hg := hu.2.1.gradient_eq_classical_on_smooth_window U hU huU
  unfold dnPairing
  calc
    _ = ∫ x in D.carrier, ⟪flux p (γ x) (gradient u x),gradient H x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      by_cases hxU : x ∈ U
      · simp only [fluxPairDensity,flux,real_inner_smul_left,hx hxU]
      · have hout : x ∉ tsupport H := fun ht ↦ hxU (hHU ht)
        have hz : gradient H x = 0 := by
          change (InnerProductSpace.toDual ℝ (Space (m+1))).symm (fderiv ℝ H x) = 0
          rw [fderiv_of_notMem_tsupport ℝ hout,map_zero]
        simp only [fluxPairDensity,hz,inner_zero_right,mul_zero]
    _ = _ := hgreen

end WeightedCalderon.WeakProblem
