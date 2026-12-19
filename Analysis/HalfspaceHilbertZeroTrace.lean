module
public import PDE.Spaces.Sobolev.Boundary.Trace.HalfSpace.Operator
public import PDE.Spaces.Sobolev.Variational.Spaces.ZeroBoundaryCoordinates

/-! Genuine native H10 has zero native Hilbert halfspace trace.
The actual trace agrees with boundary evaluation on the real smooth core.
A compact interior test is zero on the flat plane. Genuine H10 density
and trace continuity then prove zero trace for every actual H10 graph.
No boundary-value certificate or continuous state representative is used.
Reuse: PDEAtlas Team Apache-2.0 actual trace/test/density proofs,
immutable 5667695a5658fd715b2b0066e961f33fe056b258. Assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

 theorem halfspace_Hilbert_trace_H10_eq_zero {m : ℕ}
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1))) :
    trace m (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))=0 := by
  let T := (trace m).comp (h10SubtypeL (n := m+1) (Ω := HalfSpace.upper (m+1)))
  change T U=0
  refine DenseRange.induction_on denseRange_testFunctionToH10Linear U ?_ ?_
  · exact isClosed_eq T.continuous continuous_const
  · intro φ
    let φG : GlobalTestFunction m := ⟨φ.1,subset_univ _⟩
    have he : (testFunctionToH10 φ : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))=
        globalTestFunctionToUpperH1Linear m φG := by
      rw [testFunctionToH10_coe,globalTestFunctionToUpperH1Linear_eq_mk]
      rfl
    change trace m (testFunctionToH10 φ : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))=0
    rw [he,trace_smooth]
    apply Lp.ext
    filter_upwards [globalTestFunctionBoundaryLinear_apply_ae m φG,
      Lp.coeFn_zero (E := ℝ) (p := (2 : ENNReal)) (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))]
      with y hy hz
    rw [hy,hz]
    change φ.1.toFun (joinTangentialNormal (y,0))=0
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hp := φ.2 hs
    change 0 < joinTangentialNormal (y,0) (Fin.last m) at hp
    rw [joinTangentialNormal_last] at hp
    exact (lt_irrefl (0 : ℝ)) hp

 theorem halfspace_Hilbert_trace_eq_zero_of_mem_H10 {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hU : U ∈ (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule) :
    trace m U=0 :=
  halfspace_Hilbert_trace_H10_eq_zero (⟨U,hU⟩ : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))

end WeightedCalderon.Extension
