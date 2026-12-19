module

public import ChartThresholdNormalAnnulus

/-! True physical gradient amplitude from actual native component bounds.
Compact chart derivatives and genuine vector-field coordinate reconstruction
retain the sqrt(n) factor. The one outside constant precedes all H2 states,
sets and amplitudes; no unknown classical gradient or chart-norm certificate
is supplied. Codex AI; reuses actual native graph and
compact inverse-chart calculus with attribution in imported sources. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_chart_physical_amplitude {m : ℕ} [Fact (0 < m+1)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K⊆E.target) :
    ∃ C : ℝ,1≤C ∧
      ∀ (Z : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (S : Set (EuclideanSpace ℝ (Fin (m+1)))) (μ : ℝ),
      S⊆K → 0≤μ →
      (∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈S →
        |wkpBaseCoordinateCLM (partialDerivCLM i Z) x|≤μ) →
      let O : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let P := nativeH1GradientField O Z;
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈S →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖≤C*μ := by
  obtain ⟨B,D,hB,hD,hGeom⟩ := exists_actual_compact_chart_gradient_two_sided E hE hEi K hK hKt
  let C : ℝ := max (D*Real.sqrt (m+1 : ℕ)) 1
  refine ⟨C,le_max_right _ _,?_⟩
  intro Z S μ hSK hμ hcap O P
  have hp := VectorValued.ofComponentsCLM_coordinate_ae
    (fun i : Fin (m+1) => (partialDerivCLM i Z : WkpSpaceOn (m+1) 1 2 O))
      (baseIndex (m+1) 1)
  filter_upwards [hp,ae_all_iff.mpr hcap] with x hpx hcx hxS
  have hpc (i : Fin (m+1)) :
      P.val (baseIndex (m+1) 1) x i=wkpBaseCoordinateCLM (partialDerivCLM i Z) x := by
    have hh := congrArg (fun v : EuclideanSpace ℝ (Fin (m+1)) => v i) hpx
    simpa only [P,nativeH1GradientField,PiLp.toLp_apply,wkpBaseCoordinateCLM_apply] using! hh
  have hc (i : Fin (m+1)) : |P.val (baseIndex (m+1) 1) x i|≤μ := by
    rw [hpc]
    exact hcx i hxS
  have hn := euclidean_norm_le_sqrt_card_mul_of_component_bound
    (P.val (baseIndex (m+1) 1) x) μ hμ hc
  calc
    _ ≤ D*‖P.val (baseIndex (m+1) 1) x‖ := (hGeom x (hSK hxS) _).2
    _ ≤ D*(Real.sqrt (m+1 : ℕ)*μ) :=
      mul_le_mul_of_nonneg_left hn (zero_le_one.trans hD)
    _ = (D*Real.sqrt (m+1 : ℕ))*μ := by ring
    _ ≤ C*μ := mul_le_mul_of_nonneg_right (le_max_left _ _) hμ

end WeightedCalderon.CriticalRegularity
