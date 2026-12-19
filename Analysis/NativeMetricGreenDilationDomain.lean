module
public import NativeMetricGreenAllDimensionBounds
public import NativeMetricGreenDilation
import Mathlib.Tactic

/-! Genuine domain and smoothness for the uniform dilated Green bounds.
Openness at the chosen coordinate center and boundedness of the prescribed
set construct one small-dilation room. Positive separation supplies actual
off-diagonal membership. Thus the controlled jets are derivatives of a truly
smooth kernel on that set, with no domain/regularity certificate as an input.
Codex AI; Mathlib compact metric/filter algebra and
the independently reviewed native dilation and sharp-bound proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "E" => X (m+1)

theorem eventually_bounded_set_in_native_dilated_offDiagonal
    (S : Opens E) (h0 : (0 : E)∈(S : Set E))
    (D : Set (E×E)) (hD : Bornology.IsBounded D)
    (delta : ℝ) (hdelta : 0<delta)
    (hSep : ∀ p∈D,delta≤dist p.1 p.2) :
    ∀ᶠ lam in nhds (0 : ℝ),0<lam →
      D⊆OffDiagonal (nativeDilatedDomain S lam : Set E) := by
  obtain ⟨rho,hrho,hRoom⟩ := Metric.isOpen_iff.mp S.isOpen 0 h0
  obtain ⟨B,hB⟩ := hD.exists_norm_le
  let M : ℝ := max B 0+1
  have hM : 0<M := by dsimp only [M];positivity
  have hBM : B≤M := by dsimp only [M];linarith [le_max_left B 0]
  have hNear : ∀ᶠ lam in nhds (0 : ℝ),lam∈ball (0 : ℝ) (rho/M) :=
    isOpen_ball.mem_nhds (mem_ball_self (div_pos hrho hM))
  filter_upwards [hNear] with lam hLam hpos
  have hLamAbs : |lam|<rho/M := by
    simpa only [mem_ball,Real.dist_eq,sub_zero] using hLam
  have hScale : lam*M<rho :=
    (lt_div_iff₀ hM).mp ((le_abs_self lam).trans_lt hLamAbs)
  intro p hp
  have hMax : max ‖p.1‖ ‖p.2‖≤M := (hB p hp).trans hBM
  have hxNorm : ‖p.1‖≤M := (le_max_left _ _).trans hMax
  have hyNorm : ‖p.2‖≤M := (le_max_right _ _).trans hMax
  have hImage (z : E) (hz : ‖z‖≤M) : lam • z∈(S : Set E) := by
    apply hRoom
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left hz hpos.le).trans_lt hScale
  refine ⟨hImage p.1 hxNorm,hImage p.2 hyNorm,?_⟩
  exact dist_pos.mp (hdelta.trans_le (hSep p hp))

theorem nativeMetricGreen_uniform_dilation_with_smooth_domain
    (hn : 3 ≤ m+1)
    (S : Opens E) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi = T (nativeProductTestSwap S S psi))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E × E => chartVolume g p.1 * G p * chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (h0 : (0 : E) ∈ (S : Set E))
    (D : Set (E × E)) (hD : Bornology.IsBounded D)
    (delta : ℝ) (hdelta : 0 < delta)
    (hSep : ∀ p ∈ D,delta ≤ dist p.1 p.2) (j : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ lam in nhds (0 : ℝ),0 < lam →
      D⊆OffDiagonal (nativeDilatedDomain S lam : Set E) ∧
      ContDiffOn ℝ ∞ (dilatedGreen G lam) D ∧
      ∀ p ∈ D,∀ k ≤ j,‖iteratedFDeriv ℝ k (dilatedGreen G lam) p‖ ≤ C := by
  obtain ⟨C,hC,hBound⟩ :=
    nativeMetricGreen_uniform_dilation_on_bounded_separated_sets
      hn S g hg T hT hSym G hG hToff h0 D hD delta hdelta hSep j
  have hDomain := eventually_bounded_set_in_native_dilated_offDiagonal
    S h0 D hD delta hdelta hSep
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound,hDomain] with lam hB hDlam hpos
  have hInside := hDlam hpos
  have hSmooth := (native_metric_green_dilation (by omega)
    S g hg T hT hSym G hG hToff lam hpos).1
  exact ⟨hInside,hSmooth.mono hInside,hB hpos⟩

end WeightedCalderon.DistributionRegularity
