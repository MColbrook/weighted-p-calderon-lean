module
public import ActualAffineDatumBoundaryGeometry
/-! Actual capped PDE boundary size bound, uniform before the entire affine
smooth datum segment and all constitutive caps/states. The genuine barrier
geometry is constructed, not supplied. Codex AI, reusing
the attributed two-sided weak comparison and common-AE-center theorem. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem exists_actual_uniform_affine_capped_common_center_boundary_size
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (f h b : E→ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (hb : ContDiff ℝ ∞ b)
    (P : E) (hP : P ∈ frontier (D.carrier : Set E)) :
    ∃ r > 0, ∃ C > 0, ∀ t : ℝ,|t|≤1 → ∀ ε L : ℝ,0<ε → 0<L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set E),
      (wkpBaseCoordinateCLM H : E→ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)](f+t•h) →
      U-H ∈ wkp0SubmoduleOn (n:=m+1) (k:=1) (p:=2) (Ω:=(D.carrier : Set E)) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set E),
        Integrable (nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)) ∧
        (∫ x,nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set E))=0) →
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set E),
        ∀ Q∈frontier (D.carrier : Set E)∩ball P r,dist x Q<r →
          |wkpBaseCoordinateCLM U x-(f+t•h) x|≤C*dist x Q := by
  obtain ⟨r,hr,C,hC,hGeometry⟩ := exists_actual_uniform_affine_boundary_size_geometry
    D p f h b hf hh hb P hP
  refine ⟨r,hr,C,hC,?_⟩
  intro t ht ε L hε hL U H hH htrace hweak
  obtain ⟨g,hgr,hgC⟩ := hGeometry t ht
  rw [←hgr]
  let S : Set E := frontier (D.carrier : Set E)∩ball P g.radius
  have hEach : ∀ q:S,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set E),
      dist x (q:E)<g.radius → |wkpBaseCoordinateCLM U x-(f+t•h) x| ≤
        boundarySizeGeometryConstant p g*dist x (q:E) :=
    fun q => actual_capped_two_sided_boundary_size_from_geometry D p hp
      (f+t•h) b (hf.add (hh.const_smul t)) hb P g ε L hε hL U H hH htrace hweak q q.property
  have hAll := local_boundary_size_bound_common_ae
    (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)) (fun q:S=>(q:E)) continuous_subtype_val
    (wkpBaseCoordinateCLM U) (f+t•h) (boundarySizeGeometryConstant p g) g.radius hEach
  filter_upwards [hAll] with x hx Q hQ hdist
  exact (hx ⟨Q,hQ⟩ hdist).trans (mul_le_mul_of_nonneg_right hgC dist_nonneg)

end WeightedCalderon.CriticalRegularity
end
