module
public import SmoothKernelJointSymbol
public import SmoothKernelUniformSymbol
public import PartialFourierKernelJets

/-! A smooth compact kernel has an actual smoothing symbol and its genuine
Fourier quantization. The standard estimates use ALL actual mixed iterated
Frechet derivatives and (1+norm xi)^N, with a single C before ALL x and xi.
This supplies the Euclidean smooth-kernel-to-S-minus-infinity theorem.
Application to physical boundary charts and the manuscript DN operators is
separate. Codex AI; attributed pinned Mathlib Fourier,
Schwartz, multilinear and dominated integral proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OscillatoryKernel
open Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def IsSmoothingSymbol (a : E × E → ℂ) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ α β N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : E),
    (1 + ‖ξ‖) ^ N *
      ‖iteratedFDeriv ℝ β (fun ζ : E => iteratedFDeriv ℝ α
        (fun v : E => a (v,ζ)) x) ξ‖ ≤ C

def quantization (a : E × E → ℂ) (u : 𝓢(E,ℂ)) (x : E) : ℂ :=
  ∫ ξ : E, Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
    (a (x,ξ) * 𝓕 u ξ)

theorem oscillatorySymbol_uniform_mixed_decay (K : E × E → ℂ)
    (hc : HasCompactSupport K) (hs : ContDiff ℝ ∞ K) (α β N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : E),
      ‖ξ‖ ^ N *
        ‖iteratedFDeriv ℝ β (fun ζ : E => iteratedFDeriv ℝ α
          (fun v : E => oscillatorySymbol K hc hs v ζ) x) ξ‖ ≤ C := by
  let J : E × E → ℂ := fun q => K (q.1,q.1-q.2)
  have hJc : HasCompactSupport J := jointDisplacement_hasCompactSupport hc
  have hJs : ContDiff ℝ ∞ J :=
    hs.comp (contDiff_fst.prodMk (contDiff_fst.sub contDiff_snd))
  have he : ∀ x : E,
      PartialFourierKernel.partialFourier J hJc hJs x = oscillatorySymbol K hc hs x := by
    intro x
    rfl
  simpa only [he] using
    PartialFourierKernel.partialFourier_uniform_mixed_decay J hJc hJs α β N

theorem oscillatorySymbol_uniform_mixed_one_add_decay (K : E × E → ℂ)
    (hc : HasCompactSupport K) (hs : ContDiff ℝ ∞ K) (α β N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : E),
      (1 + ‖ξ‖) ^ N *
        ‖iteratedFDeriv ℝ β (fun ζ : E => iteratedFDeriv ℝ α
          (fun v : E => oscillatorySymbol K hc hs v ζ) x) ξ‖ ≤ C := by
  obtain ⟨C0,hC0,hB0⟩ := oscillatorySymbol_uniform_mixed_decay K hc hs α β 0
  obtain ⟨CN,hCN,hBN⟩ := oscillatorySymbol_uniform_mixed_decay K hc hs α β N
  refine ⟨(2 : ℝ)^N * (C0+CN),by positivity,fun x ξ => ?_⟩
  let D : ℝ := ‖iteratedFDeriv ℝ β (fun ζ : E => iteratedFDeriv ℝ α
    (fun v : E => oscillatorySymbol K hc hs v ζ) x) ξ‖
  have hD : 0 ≤ D := norm_nonneg _
  have h0 : D ≤ C0 := by simpa [D] using hB0 x ξ
  have hN : ‖ξ‖ ^ N * D ≤ CN := hBN x ξ
  by_cases hξ : ‖ξ‖ ≤ 1
  · have hp : (1+‖ξ‖)^N ≤ (2 : ℝ)^N := by gcongr; linarith
    calc
      (1+‖ξ‖)^N * D ≤ (2 : ℝ)^N * D := mul_le_mul_of_nonneg_right hp hD
      _ ≤ (2 : ℝ)^N * C0 := mul_le_mul_of_nonneg_left h0 (by positivity)
      _ ≤ (2 : ℝ)^N * (C0+CN) := by gcongr; linarith
  · have hsum : 1+‖ξ‖ ≤ 2*‖ξ‖ := by linarith
    have hp : (1+‖ξ‖)^N ≤ (2*‖ξ‖)^N := by gcongr
    calc
      (1+‖ξ‖)^N * D ≤ (2*‖ξ‖)^N * D := mul_le_mul_of_nonneg_right hp hD
      _ = (2 : ℝ)^N * (‖ξ‖^N*D) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ)^N * CN := mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ (2 : ℝ)^N * (C0+CN) := by gcongr; linarith

theorem exists_smoothing_symbol_kernel_realization (K : E × E → ℂ)
    (hc : HasCompactSupport K) (hs : ContDiff ℝ ∞ K) :
    ∃ a : E × E → ℂ, IsSmoothingSymbol a ∧
      (∀ (x ξ : E), a (x,ξ) =
        ∫ y : E, Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) *
          K (x,x-y)) ∧
      ∀ (u : 𝓢(E,ℂ)) (x : E),
        (∫ z : E, K (x,z) * u z) = quantization a u x := by
  refine ⟨fun q => oscillatorySymbol K hc hs q.1 q.2,
    ⟨oscillatorySymbol_joint_smooth K hc hs,
      oscillatorySymbol_uniform_mixed_one_add_decay K hc hs⟩,
    oscillatorySymbol_integral K hc hs,?_⟩
  intro u x
  exact kernel_operator_fourier_reconstruction K hc hs u x

end WeightedCalderon.OscillatoryKernel
