module
public import NativeProductDomainRestriction

/-! Genuine restriction of the native distribution Green datum to ANY smaller
open set. The full product-test law, actual symmetry, and the same off-diagonal
metric-density reading are derived from actual compact-test inclusion.
No connectedness, column integrability or Green restriction certificate is input.
Codex AI; root function-distribution restriction pattern,
actual root metric-test calculus and Mathlib Apache-2.0 support calculus reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_product_ofFun_restrict
    (O S : Opens (E × E)) (h : O ≤ S) (F : E × E → ℝ)
    (hS : LocallyIntegrableOn F (S : Set (E × E))
      (volume.restrict (S : Set (E × E)))) :
    (Distribution.ofFun S F (volume.restrict (S : Set (E × E))) ⊤).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun O F (volume.restrict (O : Set (E × E))) ⊤ := by
  have hO : LocallyIntegrableOn F (O : Set (E × E))
      (volume.restrict (O : Set (E × E))) :=
    (hS.mono_set h).mono_measure (Measure.restrict_mono_set volume h)
  ext Ψ
  change Distribution.ofFun S F (volume.restrict (S : Set (E × E))) ⊤
    (TestFunction.monoCLM ℝ Ψ) = _
  rw [Distribution.ofFun_apply hS,Distribution.ofFun_apply hO]
  simp_rw [native_test_inclusion_apply h]
  change (∫ z, Ψ z * F z ∂volume.restrict (S : Set (E × E))) =
    ∫ z, Ψ z * F z ∂volume.restrict (O : Set (E × E))
  have hz : ∀ z, z ∉ (O : Set (E × E)) → Ψ z * F z = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (Ψ.tsupport_subset ht)),zero_mul]
  have hi := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (S : Set (E × E))) hz
  simpa only [Measure.restrict_restrict O.isOpen.measurableSet,
    Set.inter_eq_left.mpr h] using hi.symm

theorem native_metric_green_first_law_restrict
    (hn : 0 < n) (O S : Opens E) (h : O ≤ S) (g : MetricField n)
    (hgO : SmoothMetric (O : Set E) g) (hgS : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hgS Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E)) :
    ∀ Ψ : 𝓓(nativeProductDomain O O,ℝ),
      (T.comp (TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ)))
          (nativeFirstVariableMetricNegativeTestCLM hn O O g hgO Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (O : Set E) := by
  intro Ψ
  change T ((TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
    𝓓(nativeProductDomain S S,ℝ))
      (nativeFirstVariableMetricNegativeTestCLM hn O O g hgO Ψ)) = _
  rw [← nativeFirstVariableMetricNegativeTestCLM_inclusion hn O S h g hgO hgS,hT]
  simp_rw [native_test_inclusion_apply (nativeProductDomain_mono h)]
  exact native_product_diagonal_pairing_restrict O S h (chartVolume g) Ψ

theorem native_metric_green_symmetry_restrict
    (O S : Opens E) (h : O ≤ S) (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T Ψ = T (nativeProductTestSwap S S Ψ)) :
    ∀ Ψ : 𝓓(nativeProductDomain O O,ℝ),
      (T.comp (TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ))) Ψ =
      (T.comp (TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ))) (nativeProductTestSwap O O Ψ) := by
  intro Ψ
  change T ((TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
    𝓓(nativeProductDomain S S,ℝ)) Ψ) =
      T ((TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ)) (nativeProductTestSwap O O Ψ))
  rw [← nativeProductTestSwap_inclusion O S h]
  exact hSym _

theorem native_metric_green_offDiagonal_restrict
    (O S : Opens E) (h : O ≤ S) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤) :
    (T.comp (TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
      𝓓(nativeProductDomain S S,ℝ))).comp
        (TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain O,ℝ) →L[ℝ]
          𝓓(nativeProductDomain O O,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain O)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain O : Set (E × E))) ⊤ := by
  let H : E × E → ℝ := fun z => chartVolume g z.1*G z*chartVolume g z.2
  have hρ := contDiffOn_metric_volume hg
  have hH : ContDiffOn ℝ ∞ H (OffDiagonal (S : Set E)) :=
    ((hρ.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).mul hG).mul
      (hρ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2.1))
  have hLI : LocallyIntegrableOn H (nativeOffDiagonalDomain S : Set (E × E))
      (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) :=
    hH.continuousOn.locallyIntegrableOn (nativeOffDiagonalDomain S).isOpen.measurableSet
  have hRes := native_product_ofFun_restrict (nativeOffDiagonalDomain O)
    (nativeOffDiagonalDomain S) (nativeOffDiagonalDomain_mono h) H hLI
  ext Ψ
  have he :
      (TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ))
          ((TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain O,ℝ) →L[ℝ]
            𝓓(nativeProductDomain O O,ℝ)) Ψ) =
      (TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ))
          ((TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain O,ℝ) →L[ℝ]
            𝓓(nativeOffDiagonalDomain S,ℝ)) Ψ) := by
    ext z
    rw [native_test_inclusion_apply (nativeProductDomain_mono h),
      native_test_inclusion_apply (nativeOffDiagonalDomain_le O),
      native_test_inclusion_apply (nativeOffDiagonalDomain_le S),
      native_test_inclusion_apply (nativeOffDiagonalDomain_mono h)]
  change T _ = _
  exact (congrArg (fun φ : 𝓓(nativeProductDomain S S,ℝ) => T φ) he).trans
    ((congrArg (fun D : 𝓓'(nativeOffDiagonalDomain S,ℝ) =>
      D ((TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain O,ℝ) →L[ℝ]
        𝓓(nativeOffDiagonalDomain S,ℝ)) Ψ)) hToff).trans
          (congrArg (fun D : 𝓓'(nativeOffDiagonalDomain O,ℝ) => D Ψ) hRes))

end WeightedCalderon.DistributionRegularity
end
