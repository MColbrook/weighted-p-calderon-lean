module

public import NativeMetricGreenCompactInverse
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricTestRestriction

/-! Compact tests away from a pole give the literal zero Green-test integral.
The TRUE product-distribution equation, genuine symmetry and actual smooth
off-diagonal reading construct a smooth source potential and its exact compact
inverse. True locality of the negative metric test operator keeps its support
away from the pole. No column L1, pole harmonicity or inverse certificate is
input. Codex AI, reusing Codex AI's actual native Green
projection/off-source/compact-inverse proofs and attributed Mathlib calculus. -/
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

def nativePuncturedDomain (S : Opens E) (q : E) : Opens E :=
  ⟨(S : Set E) \ {q},S.isOpen.sdiff isClosed_singleton⟩

theorem nativePuncturedDomain_le (S : Opens E) (q : E) :
    nativePuncturedDomain S q ≤ S := fun _ hx => hx.1

theorem native_metric_green_test_integral_zero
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
    (q : E) (hq : q ∈ (S : Set E))
    (φ : 𝓓(nativePuncturedDomain S q,ℝ)) :
    (∫ y, G (q,y)*(-laplace g (φ : E → ℝ) y)*chartVolume g y) = 0 := by
  let O := nativePuncturedDomain S q
  have hOS : O ≤ S := nativePuncturedDomain_le S q
  have hgO : SmoothMetric (O : Set E) g :=
    ⟨fun i j => (hg.1 i j).mono hOS,fun y hy => hg.2 y (hOS hy)⟩
  let ψ := enlargeNativeTest hOS φ
  let F := nativeMetricNegativeTestCLM hn S g hg ψ
  let Φ := nativeMetricNegativeTestCLM hn O g hgO φ
  have hF : F = enlargeNativeTest hOS Φ :=
    nativeMetricNegativeTestCLM_enlarge hn O S hOS g hgO hg φ
  have hFq : q ∉ tsupport (F : E → ℝ) := by
    rw [hF]
    change q ∉ tsupport (Φ : E → ℝ)
    intro h
    have hh := Φ.tsupport_subset h
    exact hh.2 (by simp)
  have hψq : ψ q = 0 := by
    change φ q = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hh := φ.tsupport_subset h
    exact hh.2 (by simp)
  obtain ⟨u,hu,_hPu,hI,hread⟩ :=
    native_metric_green_exists_smooth_integral_potential hn S g hg K hK G hG hKoff F
  have hEq := native_metric_green_compact_inverse_reading hn S g hg K hK hSym ψ u hu hread
  have hi := hI ⟨hq,hFq⟩
  have hz : (∫ y, G (q,y)*F y*chartVolume g y) = 0 :=
    hi.symm.trans ((hEq hq).trans hψq)
  have heF : (F : E → ℝ) = fun y => -laplace g (φ : E → ℝ) y := by
    funext y
    change (nativeMetricNegativeTestCLM hn S g hg ψ) y = _
    rw [nativeMetricNegativeTestCLM_apply]
    rfl
  rw [heF] at hz
  exact hz

end WeightedCalderon.DistributionRegularity
end
