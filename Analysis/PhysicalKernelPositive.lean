module

public import PhysicalPatchedKernel
public import PositiveRieszRows

/-! True inverse positivity implies pointwise positivity of the actual
separated-window kernel. The source extension and continuous readings
preserve positivity by proved lemmas; L2 Riesz positivity identifies the
kernel sign. The actual maximum principle discharges inverse positivity
for the uniform local Dirichlet construction. No positivity across an
unproved pole-row L2 extension is inferred.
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

 theorem sourceExtension_nonnegative {n : ℕ}
    (Ω U : Set (Space n)) (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    (F : DerivLp n 2 U) (hF : ∀ᵐ x ∂SobolevSpace.domainMeasure n U, 0 ≤ F x) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, 0 ≤ sourceExtension Ω U hU F x := by
  have hinside : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, x ∈ U → 0 ≤ F x := by
    apply (ae_restrict_iff' hU).mp
    simpa only [SobolevSpace.domainMeasure,Measure.restrict_restrict hU,inter_eq_left.mpr hUΩ] using! hF
  filter_upwards [sourceExtension_ae Ω U hU F,hinside] with x hx hi
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]
    exact hi hxU
  · rw [indicator_of_notMem hxU]

 theorem physical_kernel_rectangle_nonnegative {m : ℕ}
    (Ω : TopologicalSpace.Opens (Space (m+1))) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹((Ω : Set (Space (m+1)))))
    (hpos : ∀ F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))),
      (∀ᵐ x ∂domainMeasure Ω, 0 ≤ F x) →
        ∀ᵐ x ∂domainMeasure Ω, 0 ≤ wkpBaseCoordinateCLM (S F) x)
    (R : Set (Space (m+1))) (r : PhysicalKernelRectangle Ω p γ a S R) :
    ∀ x ∈ r.V, ∀ y ∈ r.U, 0 ≤ r.kernel (x,y) := by
  intro x hx
  let G := (r.colLp x hx).toLp (fun y => r.kernel (x,y))
  have hG : (G : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) r.U]
      fun y => r.kernel (x,y) := (r.colLp x hx).coeFn_toLp
  have hpair (F : DerivLp (m+1) 2 r.U)
      (hF : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) r.U, 0 ≤ F y) :
      0 ≤ ∫ y, G y * F y ∂SobolevSpace.domainMeasure (m+1) r.U := by
    obtain ⟨f,hf,hrep,hread⟩ := r.sourceRepresentation F
    have hsrc := sourceExtension_nonnegative Ω r.U r.hU.measurableSet r.hUΩ F hF
    have hp := hpos (sourceExtension Ω r.U r.hU.measurableSet F) hsrc
    have hr := restrictDerivLp_apply_ae r.hVΩ
      (wkpBaseCoordinateCLM (S (sourceExtension Ω r.U r.hU.measurableSet F)))
    have hfae : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) r.V, 0 ≤ f y := by
      filter_upwards [hrep,hr,ae_mono (domainMeasure_le r.hVΩ) hp] with y hy hz hnon
      rw [hy]
      change 0 ≤ restrictDerivLp r.hVΩ (wkpBaseCoordinateCLM
        (S (sourceExtension Ω r.U r.hU.measurableSet F))) y
      rw [hz]
      exact hnon
    have hfx := continuous_nonnegative_of_ae r.V r.hV f hf.continuousOn hfae x hx
    have heq : (∫ y, G y * F y ∂SobolevSpace.domainMeasure (m+1) r.U) = f x :=
      (integral_congr_ae (hG.mono fun y hy => congrArg (fun t => t * F y) hy)).trans (hread x hx).2
    rw [heq]
    exact hfx
  have hn := L2_nonnegative_of_positive_pairings (SobolevSpace.domainMeasure (m+1) r.U) G hpair
  have hnae : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) r.U, 0 ≤ r.kernel (x,y) := by
    filter_upwards [hG,hn] with y hy hz
    exact hy ▸ hz
  have hc : ContinuousOn (fun y => r.kernel (x,y)) r.U := r.smooth.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)
  exact continuous_nonnegative_of_ae r.U r.hU (fun y => r.kernel (x,y)) hc hnae

end WeightedCalderon.GreenSource
end
