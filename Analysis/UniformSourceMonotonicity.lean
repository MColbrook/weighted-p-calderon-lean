module

public import UniformPhysicalKernelPositivity

/-! True order comparison of actual continuous local readings of the
uniformly noncritical H10 source inverse. The source difference and the
proved weak maximum principle derive monotonicity from the literal source
equation and linearity; order preservation is not assumed as a field.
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
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem uniform_source_readings_mono {m : ℕ}
    (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹₀((Ω : Set (Space (m+1)))))
    (hsource : ∀ (F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))))
        (W : H¹₀((Ω : Set (Space (m+1))))),
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (S F).val x),
        wkpGradientCLM W.val x⟫_ℝ ∂domainMeasure Ω) =
        ∫ x, F x * wkpBaseCoordinateCLM W.val x ∂domainMeasure Ω)
    (F H : DerivLp (m+1) 2 (Ω : Set (Space (m+1))))
    (hFH : ∀ᵐ x ∂domainMeasure Ω, F x ≤ H x)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hVΩ : V ⊆ (Ω : Set (Space (m+1))))
    (f g : Space (m+1) → ℝ) (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hrepF : f =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (S F).val) : Space (m+1) → ℝ))
    (hrepH : g =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (S H).val) : Space (m+1) → ℝ)) :
    ∀ x ∈ V, f x ≤ g x := by
  let I := (h10SubtypeL (n := m+1) (Ω := (Ω : Set (Space (m+1))))).comp S
  have hnon : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ (H-F) x := by
    filter_upwards [Lp.coeFn_sub H F,hFH] with x hx hle
    rw [hx]
    exact sub_nonneg.mpr hle
  have hpos : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ wkpBaseCoordinateCLM (I (H-F)) x :=
    nonnegative_of_uniform_DJ_source (Nat.succ_pos m) Ω Ω.isOpen hΩb
      p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi (H-F) hnon (S (H-F)) (hsource (H-F))
  have hposV : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) V,
      0 ≤ wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (I (H-F))) x := by
    filter_upwards [restrictDerivLp_apply_ae hVΩ (wkpBaseCoordinateCLM (I (H-F))),
      ae_mono (domainMeasure_le hVΩ) hpos] with x hx hz
    change 0 ≤ restrictDerivLp hVΩ (wkpBaseCoordinateCLM (I (H-F))) x
    rw [hx]
    exact hz
  have heq : (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (I (H-F))) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) V] fun x => g x - f x := by
    rw [map_sub,map_sub,map_sub]
    filter_upwards [Lp.coeFn_sub
      (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (I H)))
      (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (I F))),hrepF,hrepH] with x hx hF hH
    rw [hx,hF,hH]
    rfl
  have hge : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) V, 0 ≤ g x - f x := by
    filter_upwards [heq,hposV] with x hx hp
    rw [← hx]
    exact hp
  intro x hx
  exact sub_nonneg.mp (continuous_nonnegative_of_ae V hV (fun z => g z - f z) (hg.sub hf) hge x hx)

end WeightedCalderon.GreenSource
end
