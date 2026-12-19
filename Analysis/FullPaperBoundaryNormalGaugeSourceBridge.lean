module
public import production_contract_full.BoundaryNormalGaugeVocabulary
public import FullPaperWeakDNSourceBridge
public import OriginalBoundaryNormal
public import IntrinsicBoundaryGauge
/-! Pure rho<0 outward normal equals the actual intrinsic normal.
The chosen rho is supplied by the original smooth-domain definition itself.
Pinned PDEAtlas Normal.DefiningFunction (Apache-2.0) proves normalization;
no chart, normal-identification or nonlinear Cauchy certificate is an input.
Codex AI; attributed native normal/flux definitions reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem selectedBoundaryDefiningFunction_frontier_zero {n : ℕ}
    (D : SmoothBoundedDomain n) (x : frontier (D.carrier : Set (Space n)))
    (y : Space n)
    (hy : y∈(selectedBoundaryDefiningFunctionData D x).room)
    (hyb : y∈frontier (D.carrier : Set (Space n))) :
    (selectedBoundaryDefiningFunctionData D x).rho y=0 := by
  let d := selectedBoundaryDefiningFunctionData D x
  have hnear : ∀ᶠ z in 𝓝 y,
      z∈(D.carrier : Set (Space n)) ↔ d.rho z<0 := by
    filter_upwards [d.room.isOpen.mem_nhds hy] with z hz
    constructor
    · intro hΩ
      have ht : z∈(d.room : Set (Space n))∩(D.carrier : Set (Space n)) := ⟨hz,hΩ⟩
      rw [d.local_domain] at ht
      exact ht.2
    · intro hr
      have ht : z∈(d.room : Set (Space n))∩{z | d.rho z<0} := ⟨hz,hr⟩
      rw [← d.local_domain] at ht
      exact ht.2
  have hc : ContinuousAt d.rho y :=
    d.smooth.continuousOn.continuousAt (d.room.isOpen.mem_nhds hy)
  have hcl : y∈closure (D.carrier : Set (Space n))∩
      closure (D.carrier : Set (Space n))ᶜ := by
    rwa [← frontier_eq_closure_inter_closure]
  have hle : d.rho y≤0 := le_of_tendsto_of_frequently hc
    (((mem_closure_iff_frequently.mp hcl.1).and_eventually hnear).mono
      (fun z hz => (hz.2.mp hz.1).le))
  have hge : 0≤d.rho y := ge_of_tendsto_of_frequently hc
    (((mem_closure_iff_frequently.mp hcl.2).and_eventually hnear).mono
      (fun z hz => le_of_not_gt (fun hr => hz.1 (hz.2.mpr hr))))
  exact le_antisymm hle hge

theorem boundaryOutwardUnitNormal_eq_source {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (x : frontier (D.carrier : Set (Space (m+1)))) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1)
      (D.carrier : Set (Space (m+1))) := (toSourceDomain D).geometricAtlas
    boundaryOutwardUnitNormal D x =
      SobolevSpace.Trace.C1.outwardUnitNormal
        (Ω := (D.carrier : Set (Space (m+1)))) x := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1)
      (D.carrier : Set (Space (m+1))) := (toSourceDomain D).geometricAtlas
  let d := selectedBoundaryDefiningFunctionData D x
  have hd : DifferentiableAt ℝ d.rho (x : Space (m+1)) :=
    (d.smooth.differentiableOn (by simp)).differentiableAt
      (d.room.isOpen.mem_nhds d.mem_room)
  have hne : fderiv ℝ d.rho (x : Space (m+1))≠0 := by
    simpa only [fderivWithin_of_isOpen d.room.isOpen d.mem_room] using d.derivative_ne_zero
  have hz : ∀ᶠ y in 𝓝 (x : Space (m+1)),
      y∈frontier (D.carrier : Set (Space (m+1))) → -d.rho y=0 := by
    filter_upwards [d.room.isOpen.mem_nhds d.mem_room] with y hy hyb
    rw [selectedBoundaryDefiningFunction_frontier_zero D x y hy hyb,neg_zero]
  have hp : ∀ᶠ y in 𝓝 (x : Space (m+1)),
      y∈(D.carrier : Set (Space (m+1))) → 0≤-d.rho y := by
    filter_upwards [d.room.isOpen.mem_nhds d.mem_room] with y hy hyΩ
    have ht : y∈(d.room : Set (Space (m+1)))∩
        (D.carrier : Set (Space (m+1))) := ⟨hy,hyΩ⟩
    rw [d.local_domain] at ht
    exact neg_nonneg.mpr ht.2.le
  have hn := SobolevSpace.Trace.C1.outwardUnitNormal_eq_of_defining_function
    (Ω := (D.carrier : Set (Space (m+1)))) x.property hd.hasFDerivAt.neg
    (neg_ne_zero.mpr hne) hz hp
  simpa only [boundaryOutwardUnitNormal,map_neg,norm_neg,smul_neg,neg_smul,neg_neg]
    using hn.symm

theorem nonlinearFlux_eq_source {n : ℕ} (p gamma : ℝ) (a : Space n) :
    nonlinearFlux p gamma a = WeightedCalderon.flux p gamma a := rfl

theorem boundaryNonlinearNormalFlux_eq_source {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (gamma u : Space (m+1)→ℝ) :
    boundaryNonlinearNormalFlux D p gamma u =
      WeightedCalderon.ConductivityMetric.originalNonlinearNormalFlux
        (toSourceDomain D) p gamma u := by
  classical
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1)
      (D.carrier : Set (Space (m+1))) := (toSourceDomain D).geometricAtlas
  funext x
  by_cases hx : x∈frontier (D.carrier : Set (Space (m+1)))
  · unfold boundaryNonlinearNormalFlux
    rw [dif_pos hx]
    change _ = SobolevSpace.Trace.C1.normalFlux
      (Ω := (D.carrier : Set (Space (m+1))))
      (fun y => WeightedCalderon.flux p (gamma y) (gradient u y)) x
    rw [SobolevSpace.Trace.C1.normalFlux_eq_inner _ hx,
      boundaryOutwardUnitNormal_eq_source D ⟨x,hx⟩]
    rfl
  · have hxS : x∉frontier ((toSourceDomain D).carrier : Set (Space (m+1))) := hx
    simp only [boundaryNonlinearNormalFlux,
      WeightedCalderon.ConductivityMetric.originalNonlinearNormalFlux,
      SobolevSpace.Trace.C1.normalFlux,dif_neg hx,dif_neg hxS]

end PalomarPaper
end
