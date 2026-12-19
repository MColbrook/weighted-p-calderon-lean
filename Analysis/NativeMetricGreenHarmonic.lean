module

public import NativeOffDiagonalSymmetry
public import NativeMetricGreenRowHarmonic

/-! The genuine smooth representative of a symmetric distribution-defined metric
Green kernel is pointwise symmetric and classically harmonic in BOTH variables
off the diagonal. True density cancellation derives function symmetry; the
derived punctured row equation and genuine local metric locality give the first
variable equation. No L1 pole column, GreenGerm, harmonicity or inverse
certificate is supplied. Codex AI, with attributed actual native
Green/source/test and metric density proofs by Codex AI. -/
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

theorem native_metric_green_offDiagonal_symmetry
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K Ψ = K (nativeProductTestSwap S S Ψ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hKoff : K.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (x : E) (hx : x ∈ (S : Set E)) (y : E) (hy : y ∈ (S : Set E)) (hxy : x ≠ y) :
    G (x,y) = G (y,x) := by
  have he := native_offDiagonal_distribution_symmetric_reading S K
    (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
    (metric_kernel_density_contDiffOn S g hg G hG) hKoff hSym
  have hxyOff : (x,y) ∈ OffDiagonal (S : Set E) := ⟨hx,hy,hxy⟩
  have hh := he hxyOff
  apply mul_left_cancel₀ (mul_ne_zero
    (metricDensity_nonzero S g hg x hx) (metricDensity_nonzero S g hg y hy))
  calc
    (chartVolume g x*chartVolume g y)*G (x,y) =
        chartVolume g x*G (x,y)*chartVolume g y := by ring
    _ = chartVolume g y*G (y,x)*chartVolume g x := hh
    _ = (chartVolume g x*chartVolume g y)*G (y,x) := by ring

theorem native_metric_green_column_harmonic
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
    (y : E) (hy : y ∈ (S : Set E)) (x : E) (hx : x ∈ (S : Set E))
    (hxy : x ≠ y) :
    laplace g (fun t => G (t,y)) x = 0 := by
  let O := nativePuncturedDomain S y
  have heq : EqOn (fun t => G (t,y)) (fun t => G (y,t)) (O : Set E) := by
    intro t ht
    have hty : t ≠ y := by simpa only [mem_singleton_iff] using ht.2
    exact native_metric_green_offDiagonal_symmetry S g hg K hSym G hG hKoff t ht.1 y hy hty
  have hxO : x ∈ (O : Set E) := ⟨hx,by simpa only [mem_singleton_iff] using hxy⟩
  have he := laplace_congrOn (g := g) (h := g) O.isOpen
    (fun _ _ => rfl) heq hxO
  exact he.trans (native_metric_green_row_harmonic
    hn S g hg K hK hSym G hG hKoff y hy x hx hxy)

end WeightedCalderon.DistributionRegularity
end
