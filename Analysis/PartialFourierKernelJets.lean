module
public import PartialFourierKernelDerivative

/-! All actual mixed physical/frequency derivatives of the partial Fourier
symbol of a compact smooth kernel have ONE rapid-decay constant before ALL
physical points and frequencies. Iterated physical jets are constructed from
actual Frechet derivatives, then proved equal to the standard iteratedFDeriv.
No jet, commutation, or symbol estimate is supplied as a hypothesis.
Codex AI; pinned Mathlib actual derivative currying,
Schwartz/Fourier and dominated integral proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PartialFourierKernel
open Set MeasureTheory Filter
open WeightedCalderon.CompactParameterIntegral
open scoped SchwartzMap FourierTransform ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem compact_kernel_linear_image {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : P × E → F) (hc : HasCompactSupport K) (L : F →L[ℝ] G) :
    HasCompactSupport (fun q => L (K q)) := by
  apply hc.mono'
  intro q hq
  by_contra hn
  exact hq (by change L (K q) = 0; rw [image_eq_zero_of_notMem_tsupport hn,L.map_zero])

theorem partialFourier_real_isometry {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (K : P × E → F) (hc : HasCompactSupport K) (hs : ContDiff ℝ ∞ K)
    (L : F ≃ₗᵢ[ℝ] G) (hL : ∀ (c : ℂ) (v : F), L (c • v) = c • L v)
    (x : P) (ξ : E) :
    partialFourier (fun q => L (K q)) (compact_kernel_linear_image K hc L.toContinuousLinearEquiv.toContinuousLinearMap)
      (L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hs) x ξ = L (partialFourier K hc hs x ξ) := by
  rw [partialFourier_integral,partialFourier_integral]
  calc
    _ = ∫ y : E, L (Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) • K (x,y)) := by
      apply integral_congr_ae
      filter_upwards with y
      exact (hL _ _).symm
    _ = _ := L.toLinearIsometry.integral_comp_comm _

def physicalJet (K : P × E → F) : (n : ℕ) → P × E → P [×n]→L[ℝ] F
  | 0,q => (continuousMultilinearCurryFin0 ℝ P F).symm (K q)
  | n+1,q =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => P) F).symm
        (physicalKernelDerivative (physicalJet K n) q)

theorem physicalJet_smooth_compact (K : P × E → F)
    (hc : HasCompactSupport K) (hs : ContDiff ℝ ∞ K) (n : ℕ) :
    ContDiff ℝ ∞ (physicalJet K n) ∧ HasCompactSupport (physicalJet K n) := by
  induction n with
  | zero =>
      let L := (continuousMultilinearCurryFin0 ℝ P F).symm
      change ContDiff ℝ ∞ (fun q => L (K q)) ∧ HasCompactSupport (fun q => L (K q))
      exact ⟨L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hs,compact_kernel_linear_image K hc L.toContinuousLinearEquiv.toContinuousLinearMap⟩
  | succ n ih =>
      let J := physicalJet K n
      let L : (P →L[ℝ] (P [×n]→L[ℝ] F)) ≃ₗᵢ[ℝ] (P [×(n+1)]→L[ℝ] F) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => P) F).symm
      change ContDiff ℝ ∞ (fun q => L (physicalKernelDerivative J q)) ∧
        HasCompactSupport (fun q => L (physicalKernelDerivative J q))
      have hL : ContDiff ℝ ∞
          (L : (P →L[ℝ] (P [×n]→L[ℝ] F)) → (P [×(n+1)]→L[ℝ] F)) := by
        simpa using (ContinuousLinearMap.contDiff (𝕜 := ℝ)
          (E := P →L[ℝ] (P [×n]→L[ℝ] F)) (F := P [×(n+1)]→L[ℝ] F) (n := ∞)
          L.toContinuousLinearEquiv.toContinuousLinearMap)
      have hD : ContDiff ℝ ∞ (physicalKernelDerivative J) :=
        physicalKernelDerivative_smooth J ih.1
      exact ⟨hL.comp hD,
        compact_kernel_linear_image (physicalKernelDerivative J)
          (physicalKernelDerivative_hasCompactSupport J ih.2) L.toContinuousLinearEquiv.toContinuousLinearMap⟩

theorem physicalJet_eq_iteratedFDeriv (K : P × E → F)
    (hc : HasCompactSupport K) (hs : ContDiff ℝ ∞ K) (n : ℕ) :
    ∀ (x : P) (y : E),
      physicalJet K n (x,y) = iteratedFDeriv ℝ n (fun v : P => K (v,y)) x := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
      intro x y
      change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => P) F).symm
        (physicalKernelDerivative (physicalJet K n) (x,y)) = _
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp only [Function.comp_apply]
      congr 1
      have hd := parameterDerivative_hasFDerivAt
        (fun v y => physicalJet K n (v,y)) (physicalJet_smooth_compact K hc hs n).1 x y
      have he : (fun v : P => physicalJet K n (v,y)) =
          iteratedFDeriv ℝ n (fun v : P => K (v,y)) := funext (fun v => ih v y)
      have hfd := hd.fderiv
      change fderiv ℝ (fun v : P => physicalJet K n (v,y)) x =
        physicalKernelDerivative (physicalJet K n) (x,y) at hfd
      simpa only [he] using hfd.symm

theorem partialFourier_physicalJet (K : P × E → F)
    (hc : HasCompactSupport K) (hs : ContDiff ℝ ∞ K) (n : ℕ) :
    ∀ (x : P) (ξ : E),
      partialFourier (physicalJet K n) (physicalJet_smooth_compact K hc hs n).2
        (physicalJet_smooth_compact K hc hs n).1 x ξ =
      iteratedFDeriv ℝ n (fun v : P => partialFourier K hc hs v ξ) x := by
  induction n with
  | zero =>
      intro x ξ
      let L := (continuousMultilinearCurryFin0 ℝ P F).symm
      exact partialFourier_real_isometry K hc hs L (by intro c v; ext z; rfl) x ξ
  | succ n ih =>
      intro x ξ
      let J := physicalJet K n
      have hJ := physicalJet_smooth_compact K hc hs n
      let D := physicalKernelDerivative J
      have hDc := physicalKernelDerivative_hasCompactSupport J hJ.2
      have hDs := physicalKernelDerivative_smooth J hJ.1
      let L : (P →L[ℝ] (P [×n]→L[ℝ] F)) ≃ₗᵢ[ℝ] (P [×(n+1)]→L[ℝ] F) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => P) F).symm
      have hD : partialFourier D hDc hDs x ξ =
          fderiv ℝ (fun v : P => partialFourier J hJ.2 hJ.1 v ξ) x :=
        (partialFourier_hasFDerivAt J hJ.2 hJ.1 x ξ).fderiv.symm
      have he : (fun v : P => partialFourier J hJ.2 hJ.1 v ξ) =
          iteratedFDeriv ℝ n (fun v : P => partialFourier K hc hs v ξ) :=
        funext (fun v => ih v ξ)
      calc
        _ = L (partialFourier D hDc hDs x ξ) :=
          partialFourier_real_isometry D hDc hDs L (by intro c v; ext z; rfl) x ξ
        _ = L (fderiv ℝ (fun v : P => partialFourier J hJ.2 hJ.1 v ξ) x) := congrArg L hD
        _ = _ := by rw [he]; rfl

theorem partialFourier_uniform_mixed_decay (K : P × E → F)
    (hc : HasCompactSupport K) (hs : ContDiff ℝ ∞ K) (a b k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : P) (ξ : E),
      ‖ξ‖ ^ k *
        ‖iteratedFDeriv ℝ b
          (fun ζ : E => iteratedFDeriv ℝ a
            (fun v : P => partialFourier K hc hs v ζ) x) ξ‖ ≤ C := by
  let J := physicalJet K a
  have hJ := physicalJet_smooth_compact K hc hs a
  obtain ⟨C,hC,hB⟩ :=
    SchwartzSlices.fourier_slices_uniform_decay (hJ.2.toSchwartzMap hJ.1) k b
  refine ⟨C,hC,fun x ξ => ?_⟩
  have he : (fun ζ : E => iteratedFDeriv ℝ a
      (fun v : P => partialFourier K hc hs v ζ) x) =
      (partialFourier J hJ.2 hJ.1 x : E → P [×a]→L[ℝ] F) :=
    funext (fun ζ => (partialFourier_physicalJet K hc hs a x ζ).symm)
  rw [he]
  exact hB x ξ

end WeightedCalderon.PartialFourierKernel
