module
public import ActualIntervalWeightResistance
public import CompactWeakDensity
/-! Original one-dimensional Dirichlet solutions for every endpoint pair and
every genuine native fractional boundary datum. The compact equation is extended
to every W01p test by the proved density theorem. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OneDimensional
open Set MeasureTheory Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_original_interval_solution
    (p : ℝ) (hp : 1<p) (a b : ℝ) (hab : a<b)
    (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma)
    (A B : ℝ) :
    ∃ u : Space 1 → ℝ, ContDiff ℝ ∞ u ∧
      u (point a)=A ∧ u (point b)=B ∧
      IsWeakSolution (intervalDomain a b hab).carrier p gamma u (gradient u) ∧
      ∀ x∈closure ((intervalDomain a b hab).carrier : Set (Space 1)),
        flux p (gamma x) (gradient u x)=
          point (normalizedFlux p (originalResistance p gamma a b) A B) := by
  let D := intervalDomain a b hab
  obtain ⟨c,hc,hcEq⟩ := exists_interval_smooth_log a b hab gamma hgamma
  have hR := resistance_eq_original_of_interval_log p gamma c a b hab hcEq
  let u : Space 1 → ℝ := fun x => primitiveSolution p c a b A B (x 0)
  let j := normalizedFlux p (originalResistance p gamma a b) A B
  have huc : ContDiff ℝ ∞ u := by
    exact (primitiveSolution_contDiff p c hc a b A B).comp coordinate.contDiff
  have hends := primitiveSolution_endpoints p c hc a b hab A B
  have hfield : ∀ x∈closure (D.carrier : Set (Space 1)),
      flux p (gamma x) (gradient u x)=point j := by
    intro x hx
    have hxc := (closure_intervalDomain a b hab x).mp hx
    have he := hcEq (x 0) hxc
    rw [point_coord] at he
    rw [← he]
    simpa only [u,j,hR] using primitive_lift_constant_flux p hp c hc a b A B x
  have hmem := actual_global_C1_memW1p D p u (huc.of_le (by norm_num))
  have hflux : MemLp (fun x => flux p (gamma x) (gradient u x))
      (GraphDistribution.dualExponent (ENNReal.ofReal p)) (domainMeasure D.carrier) := by
    have hae : (fun _ : Space 1 => point j)=ᵐ[domainMeasure D.carrier]
        (fun x => flux p (gamma x) (gradient u x)) := by
      filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
      exact (hfield x (subset_closure hx)).symm
    exact MemLp.ae_eq hae (continuousOn_closure_gradient_memLp D
      (fun _ => point j) continuousOn_const _)
  have hconst : ∀ phi : SmoothTest D.carrier,
      (∫ x : Space 1,⟪point j,gradient (phi : Space 1 → ℝ) x⟫_ℝ)=0 :=
    Nonlinear.actual_C1_divergence_zero_compact_tests D.carrier
      (fun _ => point j) contDiffOn_const (by
        intro x _
        simp [PDE.divergence,PDE.partialDeriv])
  have hzero : ∀ phi : SmoothTest D.carrier,
      (∫ x : Space 1,⟪flux p (gamma x) (gradient u x),
        gradient (phi : Space 1 → ℝ) x⟫_ℝ)=0 := by
    intro phi
    calc
      _ = ∫ x : Space 1,⟪point j,gradient (phi : Space 1 → ℝ) x⟫_ℝ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by
          change ⟪flux p (gamma x) (gradient u x),gradient (phi : Space 1 → ℝ) x⟫_ℝ=
            ⟪point j,gradient (phi : Space 1 → ℝ) x⟫_ℝ
          by_cases hx : x∈(D.carrier : Set (Space 1))
          · rw [hfield x (subset_closure hx)]
          · have hs : x∉tsupport (phi : Space 1 → ℝ) :=
              fun hh => hx (phi.tsupport_subset hh)
            have hz : gradient (phi : Space 1 → ℝ) x=0 := by
              change (InnerProductSpace.toDual ℝ (Space 1)).symm
                (fderiv ℝ (phi : Space 1 → ℝ) x)=0
              rw [fderiv_of_notMem_tsupport ℝ hs,map_zero]
            rw [hz,inner_zero_right,inner_zero_right])
      _ = 0 := hconst phi
  refine ⟨u,huc,hends.1,hends.2,?_,hfield⟩
  exact Nonlinear.isWeakSolution_of_compact_tests_and_flux_memLp
    p hp gamma u (gradient u) hmem hflux hzero

theorem interval_solution_has_trace_of_affine
    {p : ℝ} [Fact (1≤ENNReal.ofReal p)] (a b : ℝ) (hab : a<b)
    (u : Space 1 → ℝ) (hu : MemW1p (intervalDomain a b hab).carrier p u (gradient u))
    (huc : Continuous u) (A B : ℝ) (hA : u (point a)=A) (hB : u (point b)=B) :
    geometricTrace (intervalDomain a b hab) hu =
      geometricTrace (intervalDomain a b hab)
        (actual_global_C1_memW1p (intervalDomain a b hab) p
          (affineLift a b A B) ((affineLift_contDiff a b A B).of_le (by norm_num))) := by
  apply geometricTrace_eq_of_frontier_eq _ _ _ hu _ huc
    (affineLift_contDiff a b A B).continuous
  intro x hx
  rcases (frontier_intervalDomain a b hab x).mp hx with rfl | rfl
  · exact hA.trans (affineLift_endpoints a b hab A B).1.symm
  · exact hB.trans (affineLift_endpoints a b hab A B).2.symm

theorem exists_interval_weak_solution_for_every_native_datum
    {p : ℝ} [Fact (1≤ENNReal.ofReal p)] (hp : 1<p)
    (a b : ℝ) (hab : a<b) (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma)
    (F : BoundaryData (intervalDomain a b hab) p) :
    ∃ (u : Space 1 → ℝ)
      (hu : IsWeakSolution (intervalDomain a b hab).carrier p gamma u (gradient u)),
      geometricTrace (intervalDomain a b hab) hu.2.1=
        boundaryValue (intervalDomain a b hab) F := by
  obtain ⟨A,B,hF⟩ := exists_affine_lift_of_every_native_datum a b hab F
  obtain ⟨u,huc,hA,hB,hu,_⟩ :=
    exists_original_interval_solution p hp a b hab gamma hgamma A B
  exact ⟨u,hu,(interval_solution_has_trace_of_affine a b hab u hu.2.1
    huc.continuous A B hA hB).trans hF⟩

end WeightedCalderon.OneDimensional
end
