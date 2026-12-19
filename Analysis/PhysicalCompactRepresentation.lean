module

public import PhysicalCompactRectangles
public import SupportedWindowIdentity

/-! The actual globally patched physical kernel represents every actual
compact L2 source away from its support. One constructed source rectangle
contains the whole compact support; actual extension/restriction and
measure identities give global integrability and the literal integral.
The empty-support/zero-source case is proved separately. No L2 pole row
or diagonal distribution law is asserted.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹((Ω : Set (Space (m+1)))))
    (R : Set (Space (m+1)))
    (cover : ∀ q ∈ regularOffDiagonal R,
      ∃ r : PhysicalKernelRectangle Ω p γ a S R, q.1 ∈ r.V ∧ q.2 ∈ r.U)
local notation "G" => physicalPatchedKernel Ω p γ a S R cover

 theorem physicalPatchedKernel_represents_supported_window
    (r : PhysicalKernelRectangle Ω p γ a S R)
    (F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))))
    (hF : ∀ᵐ y ∂domainMeasure Ω, y ∉ r.U → F y = 0) :
    ∃ f : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f r.V ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) r.V]
        (wkpBaseCoordinateCLM (restrictCLM r.hV.measurableSet r.hVΩ (S F)) : Space (m+1) → ℝ) ∧
      ∀ x ∈ r.V, Integrable (fun y => G (x,y) * F y) (domainMeasure Ω) ∧
        (∫ y, G (x,y) * F y ∂domainMeasure Ω) = f x := by
  let FU := restrictDerivLp r.hUΩ F
  have hext := sourceExtension_restrict_of_support Ω r.U r.hU.measurableSet r.hUΩ F hF
  obtain ⟨f,hf,hrep,hread⟩ := physicalPatchedKernel_source_representation Ω p γ a S R cover r FU
  rw [hext] at hrep
  refine ⟨f,hf,hrep,fun x hx => ?_⟩
  have heq : (fun y => G (x,y) * FU y) =ᵐ[SobolevSpace.domainMeasure (m+1) r.U]
      fun y => G (x,y) * F y := by
    filter_upwards [restrictDerivLp_apply_ae r.hUΩ F] with y hy
    rw [hy]
  have hzero : ∀ᵐ y ∂domainMeasure Ω, y ∉ r.U → G (x,y) * F y = 0 := by
    filter_upwards [hF] with y hy hyU
    rw [hy hyU,mul_zero]
  obtain ⟨hint,hintEq⟩ := supported_integral_from_window Ω r.U r.hU.measurableSet r.hUΩ
    (fun y => G (x,y) * F y) hzero ((hread x hx).1.congr heq)
  exact ⟨hint,hintEq.trans ((integral_congr_ae heq).symm.trans (hread x hx).2)⟩

 theorem physicalPatchedKernel_represents_compact_source
    (hR : IsOpen R) (hRΩ : R ⊆ (Ω : Set (Space (m+1))))
    (c C N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hlo : ∀ z ∈ R, c ≤ γ z) (hhi : ∀ z ∈ R, γ z ≤ C)
    (hane : ∀ z ∈ R, a z ≠ 0) (hahi : ∀ z ∈ R, ‖a z‖ ≤ N)
    (hsource : ∀ F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))), ∀ ψ : SmoothTest Ω,
      (∀ y ∈ tsupport (ψ : Space (m+1) → ℝ), a y ≠ 0) →
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (S F) y),
        gradient (ψ : Space (m+1) → ℝ) y⟫_ℝ ∂domainMeasure Ω) =
        ∫ y, F y * ψ y ∂domainMeasure Ω)
    (hsym : ∀ F H : DerivLp (m+1) 2 (Ω : Set (Space (m+1))),
      ⟪wkpBaseCoordinateCLM (S F),H⟫_ℝ = ⟪F,wkpBaseCoordinateCLM (S H)⟫_ℝ)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))))
    (hF : ∀ᵐ y ∂domainMeasure Ω, y ∉ K → F y = 0)
    (x : Space (m+1)) (hx : x ∈ R) (hxK : x ∉ K) :
    ∃ (V : Set (Space (m+1))) (hV : IsOpen V) (hVΩ : V ⊆ (Ω : Set (Space (m+1)))),
      x ∈ V ∧ ∃ f : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
        f =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (S F)) : Space (m+1) → ℝ) ∧
        Integrable (fun y => G (x,y) * F y) (domainMeasure Ω) ∧
          (∫ y, G (x,y) * F y ∂domainMeasure Ω) = f x := by
  by_cases hneK : K.Nonempty
  · obtain ⟨r,hKU,hxV⟩ := exists_physical_rectangle_for_compact_source Ω p γ a S R hR hRΩ
      c C N hp hc hC hN hγ ha hlo hhi hane hahi hsource hsym K hK hKR hneK x hx hxK
    have hFU : ∀ᵐ y ∂domainMeasure Ω, y ∉ r.U → F y = 0 := by
      filter_upwards [hF] with y hy hyU
      exact hy (fun hyK => hyU (hKU hyK))
    obtain ⟨f,hf,hrep,hread⟩ := physicalPatchedKernel_represents_supported_window Ω p γ a S R cover r F hFU
    exact ⟨r.V,r.hV,r.hVΩ,hxV,f,hf,hrep,(hread x hxV).1,(hread x hxV).2⟩
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hneK
    have hFzero : F = 0 := by
      apply Lp.ext
      filter_upwards [hF,Lp.coeFn_zero ℝ 2 (domainMeasure Ω)] with y hy hz
      exact (hy (by simp [hKempty])).trans hz.symm
    have hrep : (fun _ : Space (m+1) => (0 : ℝ)) =ᵐ[SobolevSpace.domainMeasure (m+1) R]
        (wkpBaseCoordinateCLM (restrictCLM hR.measurableSet hRΩ (S F)) : Space (m+1) → ℝ) := by
      rw [hFzero,map_zero,map_zero,map_zero]
      exact (Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure (m+1) R)).symm
    have heq : (fun y => G (x,y) * F y) =ᵐ[domainMeasure Ω] fun _ => (0 : ℝ) := by
      rw [hFzero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Ω)] with y hy
      simp only [hy,Pi.zero_apply,mul_zero]
    refine ⟨R,hR,hRΩ,hx,fun _ => 0,contDiffOn_const,hrep,?_ ,?_⟩
    · have hzeroInt : Integrable (fun _ : Space (m+1) => (0 : ℝ)) (domainMeasure Ω) := by simp
      exact hzeroInt.congr heq.symm
    · simpa only [integral_zero] using integral_congr_ae heq

end WeightedCalderon.GreenSource
end
