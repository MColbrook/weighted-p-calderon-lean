module
public import SupportedSmoothExtension
public import MatrixTwoRoomCutoffKernel

/-! An actual compact INTERIOR scalar cutoff converts a jointly
within-closure smooth kernel into ONE genuinely globally smooth compact
kernel. No ambient extension of boundary jets is assumed. The literal
localized function agrees with the original kernel wherever both real
cutoff values are one.
Codex AI; attributed supported smooth gluing
and pinned product/ContDiff/compactness calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open WeightedCalderon.WeakProblem
open Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem smooth_compact_interior_kernel_localization
    (D : SmoothBoundedDomain (m+1))
    (K : Space (m+1) × Space (m+1) → ℝ)
    (hK : ContDiffOn ℝ ∞ K (closure (D.carrier : Set (Space (m+1))) ×ˢ
      closure (D.carrier : Set (Space (m+1)))))
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hψ : tsupport ψ.toFun⊆(D.carrier : Set (Space (m+1)))) :
    let H := fun z : Space (m+1) × Space (m+1) =>
      ψ.toFun z.1*ψ.toFun z.2*K z
    ContDiff ℝ ∞ H ∧ HasCompactSupport H := by
  dsimp only
  let H := fun z : Space (m+1) × Space (m+1) => ψ.toFun z.1*ψ.toFun z.2*K z
  have hOn : ContDiffOn ℝ ∞ H ((D.carrier : Set (Space (m+1))) ×ˢ
      (D.carrier : Set (Space (m+1)))) :=
    ((ψ.contDiff.comp contDiff_fst).mul
      (ψ.contDiff.comp contDiff_snd)).contDiffOn.mul
        (hK.mono (fun z hz => ⟨subset_closure hz.1,subset_closure hz.2⟩))
  have hZero : ∀ z∉(tsupport ψ.toFun ×ˢ tsupport ψ.toFun),H z=0 := by
    intro z hz
    by_cases h1 : z.1∈tsupport ψ.toFun
    · have h2 : z.2∉tsupport ψ.toFun := fun h2 => hz ⟨h1,h2⟩
      dsimp only [H]
      rw [image_eq_zero_of_notMem_tsupport h2,mul_zero,zero_mul]
    · dsimp only [H]
      rw [image_eq_zero_of_notMem_tsupport h1,zero_mul,zero_mul]
  exact WeightedCalderon.BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact
    ((D.carrier : Set (Space (m+1))) ×ˢ (D.carrier : Set (Space (m+1))))
    (tsupport ψ.toFun ×ˢ tsupport ψ.toFun)
    (D.carrier.isOpen.prod D.carrier.isOpen)
    (ψ.hasCompactSupport.prod ψ.hasCompactSupport)
    (fun z hz => ⟨hψ hz.1,hψ hz.2⟩) H hOn hZero

end WeightedCalderon.PhysicalExterior
