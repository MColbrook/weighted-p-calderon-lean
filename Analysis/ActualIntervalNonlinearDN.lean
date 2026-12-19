module
public import ActualIntervalOriginalWeakSolution
/-! Full interval DN map on EVERY native fractional datum, with the original
coefficient pairing for ALL weak solutions and ALL Sobolev test lifts.
Codex AI; weak-DN independence from GeometricDN. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OneDimensional
open Set MeasureTheory
open WeightedCalderon.WeakProblem
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p : ℝ} [Fact (1≤ENNReal.ofReal p)]

def intervalNonlinearDN (hp : 1<p) (a b : ℝ) (hab : a<b)
    (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma) :
    BoundaryData (intervalDomain a b hab) p →
      (BoundaryData (intervalDomain a b hab) p →L[ℝ] ℝ) :=
  fun F =>
    let h := exists_interval_weak_solution_for_every_native_datum hp a b hab gamma hgamma F
    weakDN (intervalDomain a b hab) hgamma h.choose_spec.choose

theorem intervalNonlinearDN_eq_weakDN (hp : 1<p) (a b : ℝ) (hab : a<b)
    (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma)
    {u : Space 1 → ℝ} {g : Space 1 → Space 1}
    (hu : IsWeakSolution (intervalDomain a b hab).carrier p gamma u g)
    (F : BoundaryData (intervalDomain a b hab) p)
    (htrace : geometricTrace (intervalDomain a b hab) hu.2.1=
      boundaryValue (intervalDomain a b hab) F) :
    intervalNonlinearDN hp a b hab gamma hgamma F=
      weakDN (intervalDomain a b hab) hgamma hu := by
  let h := exists_interval_weak_solution_for_every_native_datum hp a b hab gamma hgamma F
  exact weakDN_eq_of_geometricTrace_eq (intervalDomain a b hab) hgamma
    h.choose_spec.choose hu (h.choose_spec.choose_spec.trans htrace.symm)

theorem intervalNonlinearDN_isGeometricDN (hp : 1<p) (a b : ℝ) (hab : a<b)
    (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma)
    (F : BoundaryData (intervalDomain a b hab) p) :
    IsGeometricDN (intervalDomain a b hab) gamma F
      (intervalNonlinearDN hp a b hab gamma hgamma F) := by
  obtain ⟨u,hu,ht⟩ :=
    exists_interval_weak_solution_for_every_native_datum hp a b hab gamma hgamma F
  rw [intervalNonlinearDN_eq_weakDN hp a b hab gamma hgamma hu F ht]
  exact weakDN_isGeometricDN _ hgamma hu F ht

theorem intervalNonlinearDN_apply (hp : 1<p) (a b : ℝ) (hab : a<b)
    (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma)
    {u H : Space 1 → ℝ} {g h : Space 1 → Space 1}
    (hu : IsWeakSolution (intervalDomain a b hab).carrier p gamma u g)
    (F : BoundaryData (intervalDomain a b hab) p)
    (htrace : geometricTrace (intervalDomain a b hab) hu.2.1=
      boundaryValue (intervalDomain a b hab) F)
    (Phi : BoundaryData (intervalDomain a b hab) p)
    (hH : MemW1p (intervalDomain a b hab).carrier p H h)
    (hPhi : geometricTrace (intervalDomain a b hab) hH=
      boundaryValue (intervalDomain a b hab) Phi) :
    intervalNonlinearDN hp a b hab gamma hgamma F Phi=
      dnPairing (intervalDomain a b hab).carrier p gamma g h := by
  rw [intervalNonlinearDN_eq_weakDN hp a b hab gamma hgamma hu F htrace]
  exact weakDN_extension_independent _ hgamma hu Phi hH hPhi

theorem intervalNonlinearDN_affine_response (hp : 1<p)
    (a b : ℝ) (hab : a<b) (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma)
    (F Phi : BoundaryData (intervalDomain a b hab) p) (A B C D0 : ℝ)
    (hF : geometricTrace (intervalDomain a b hab)
      (actual_global_C1_memW1p (intervalDomain a b hab) p (affineLift a b A B)
        ((affineLift_contDiff a b A B).of_le (by norm_num)))=
          boundaryValue (intervalDomain a b hab) F)
    (hPhi : geometricTrace (intervalDomain a b hab)
      (actual_global_C1_memW1p (intervalDomain a b hab) p (affineLift a b C D0)
        ((affineLift_contDiff a b C D0).of_le (by norm_num)))=
          boundaryValue (intervalDomain a b hab) Phi) :
    intervalNonlinearDN hp a b hab gamma hgamma F Phi=
      normalizedFlux p (originalResistance p gamma a b) A B*(D0-C) := by
  let D := intervalDomain a b hab
  let j := normalizedFlux p (originalResistance p gamma a b) A B
  obtain ⟨u,huc,hA,hB,hu,hField⟩ :=
    exists_original_interval_solution p hp a b hab gamma hgamma A B
  have htrace := (interval_solution_has_trace_of_affine a b hab u hu.2.1
    huc.continuous A B hA hB).trans hF
  rw [intervalNonlinearDN_apply hp a b hab gamma hgamma hu F htrace Phi
    (actual_global_C1_memW1p D p (affineLift a b C D0)
      ((affineLift_contDiff a b C D0).of_le (by norm_num))) hPhi]
  have heq : fluxPairDensity p gamma (gradient u) (gradient (affineLift a b C D0))
      =ᵐ[domainMeasure D.carrier] fun _ => j*((D0-C)/(b-a)) := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    have hf := hField x (subset_closure hx)
    change fluxPairDensity p gamma (gradient u) (gradient (affineLift a b C D0)) x=_
    calc
      _ = ⟪flux p (gamma x) (gradient u x),gradient (affineLift a b C D0) x⟫_ℝ := by
        simp [fluxPairDensity,flux,real_inner_smul_left,mul_assoc]
      _ = j*((D0-C)/(b-a)) := by
        rw [hf,gradient_affineLift,inner_point_eq]
        rfl
  change (∫ x,fluxPairDensity p gamma (gradient u) (gradient (affineLift a b C D0)) x
    ∂domainMeasure D.carrier)=j*(D0-C)
  rw [integral_congr_ae heq]
  simp only [integral_const,domainMeasure,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]
  rw [volume_intervalDomain a b hab,ENNReal.toReal_ofReal (by linarith : 0≤b-a)]
  have hn : b-a≠0 := by linarith
  field_simp [hn]

theorem intervalNonlinearDN_eq_of_resistance_eq (hp : 1<p)
    (a b : ℝ) (hab : a<b) (gamma1 gamma2 : Space 1 → ℝ)
    (hgamma1 : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma1)
    (hgamma2 : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma2)
    (hR : originalResistance p gamma1 a b=originalResistance p gamma2 a b) :
    intervalNonlinearDN hp a b hab gamma1 hgamma1=
      intervalNonlinearDN hp a b hab gamma2 hgamma2 := by
  funext F
  obtain ⟨A,B,hF⟩ := exists_affine_lift_of_every_native_datum a b hab F
  apply ContinuousLinearMap.ext
  intro Phi
  obtain ⟨C,D0,hPhi⟩ := exists_affine_lift_of_every_native_datum a b hab Phi
  rw [intervalNonlinearDN_affine_response hp a b hab gamma1 hgamma1 F Phi A B C D0 hF hPhi,
    intervalNonlinearDN_affine_response hp a b hab gamma2 hgamma2 F Phi A B C D0 hF hPhi,hR]

end WeightedCalderon.OneDimensional
end
