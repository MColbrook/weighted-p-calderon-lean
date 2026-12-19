module

public import NativeMetricGreenTestZero
public import NativeSmoothMetricHarmonic

/-! Classical second-variable harmonicity of the actual smooth off-diagonal
reading of a native metric Green distribution. The true product Green law,
distribution symmetry and native off-diagonal representation DERIVE every
punctured test identity. Actual density function distributions and metric
elliptic regularity give the ORIGINAL pointwise Laplace equation.
No column L1, pole harmonicity, inverse or regularity certificate is supplied.
Codex AI, with attributed actual native projection/compact inverse
by Codex AI and genuine native metric regularity. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
open CalderonN
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_metric_green_row_harmonic
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K Ψ = K (nativeProductTestSwap S S Ψ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hKoff : K.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (q : E) (hq : q ∈ (S : Set E)) (x : E) (hx : x ∈ (S : Set E))
    (hxq : x ≠ q) :
    laplace g (fun y => G (q,y)) x = 0 := by
  let O := nativePuncturedDomain S q
  have hOS : O ≤ S := nativePuncturedDomain_le S q
  have hgO : SmoothMetric (O : Set E) g :=
    ⟨fun i j => (hg.1 i j).mono hOS,fun y hy => hg.2 y (hOS hy)⟩
  have hw : ContDiffOn ℝ ∞ (fun y => G (q,y)) (O : Set E) :=
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨hq,hy.1,fun h => hy.2 (by simpa using h.symm)⟩)
  have hρ := contDiffOn_metric_volume hgO
  have hLI : LocallyIntegrableOn (fun y => chartVolume g y*G (q,y))
      (O : Set E) (volume.restrict (O : Set E)) :=
    (hρ.mul hw).continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hact (φ : 𝓓(O,ℝ)) :
      Distribution.ofFun O (fun y => chartVolume g y*G (q,y))
        (volume.restrict (O : Set E)) ⊤
        (nativeMetricNegativeTestCLM hn O g hgO φ) = 0 := by
    rw [Distribution.ofFun_apply hLI]
    have hz := native_metric_green_test_integral_zero
      hn S g hg K hK hSym G hG hKoff q hq φ
    calc
      _ = ∫ y in (O : Set E), G (q,y)*(-laplace g (φ : E → ℝ) y)*chartVolume g y := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => by
          change (nativeMetricNegativeTestCLM hn O g hgO φ) y •
            (chartVolume g y*G (q,y)) =
              G (q,y)*(-laplace g (φ : E → ℝ) y)*chartVolume g y
          rw [nativeMetricNegativeTestCLM_apply]
          simp only [smul_eq_mul]
          ring)
      _ = ∫ y, G (q,y)*(-laplace g (φ : E → ℝ) y)*chartVolume g y := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        have hzero : (nativeMetricNegativeTestCLM hn O g hgO φ) y = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h =>
            hy ((nativeMetricNegativeTestCLM hn O g hgO φ).tsupport_subset h))
        rw [← nativeMetricNegativeTestCLM_apply hn O g hgO φ y,hzero,mul_zero,zero_mul]
      _ = 0 := hz
  have hxO : x ∈ (O : Set E) := ⟨hx,by simpa only [mem_singleton_iff] using hxq⟩
  exact native_smooth_metric_harmonic_of_action_zero
    hn O g hgO (fun y => G (q,y)) hw hact x hxO

end WeightedCalderon.DistributionRegularity
end
