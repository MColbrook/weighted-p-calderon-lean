module
public import ActualAffineDatumChartComponentTrace
public import SourceUniformChartComponentTrace
/-! Common full compact-chart traces for the entire affine datum family. The genuine finite cover is fixed before t; only the SAME-state H2 realization is selected afterwards. Codex AI, adapting the attributed original analytic trace/locality proof without changing any ancestor. -/
@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace WeightedCalderon.WeakProblem
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_uniform_affine_full_chart_component_traces {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f h b : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (hb : ContDiff ℝ ∞ b)
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (a : Fin A.N) (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (θ : _root_.TestFunction (⊤ : Opens (Space (m+1))) ℝ ⊤)
    (hθtarget : tsupport θ.toFun ⊆ (A.chart a).target)
    (hθrange : ∀ x,0 ≤ θ.toFun x ∧ θ.toFun x≤1) :
    ∃ C : ℝ,0 < C ∧ ∀ t : ℝ,|t|≤1 → ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] (f+t•h) →
      ∀ htrace : U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))),
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z) (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∃ (W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))))
        (V : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U-H ∧
        (∀ i,baseRepresentative (cutoffCLM θ (V i))
          =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
            fun y => θ.toFun y*derivCoordCLM i
              (⟨U-H,htrace⟩ : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) ((A.chart a).symm y)) ∧
        ∀ i,∀ᵐ y : Space m,|trace m (cutoffCLM θ (V i)) y|≤C := by
  classical
  let K : Set (Space m) := tsupport (smoothBoundaryValue θ.toFun)
  have hK : IsCompact K := smoothBoundaryValue_hasCompactSupport θ.hasCompactSupport
  have hpoint (z : K) := by
    have hzT : joinTangentialNormal (z.val,0) ∈ (A.chart a).target :=
      hθtarget (actual_boundary_tsupport_maps_into_cutoff_tsupport θ z.property)
    obtain ⟨hP,hPe,hback⟩ := actual_inverse_flat_boundary_point A a z.val hzT
    exact exists_actual_uniform_affine_capped_chart_component_traces D p hp f h b hf hh hb A a he hei
      ((A.chart a).symm (joinTangentialNormal (z.val,0))) hP hPe
  choose r B ξ hr hB hξtarget hξone hξrange hbuild using hpoint
  have hback (z : K) : A.chart a ((A.chart a).symm (joinTangentialNormal (z.val,0)))=
      joinTangentialNormal (z.val,0) := (A.chart a).right_inv
    (hθtarget (actual_boundary_tsupport_maps_into_cutoff_tsupport θ z.property))
  obtain ⟨_,_,_,_,hcut⟩ := exists_ball_cutoffs_with_first_second_coordinate_bounds (n := m+1)
  have hβexists (z : K) := hcut (joinTangentialNormal (z.val,0)) (r z/4) (r z/2)
    (by linarith [hr z]) (by linarith [hr z])
  choose β hβsupport hβone hβrange hβfirst hβsecond using hβexists
  let O : K → Set (Space m) := fun z =>
    (fun y : Space m => joinTangentialNormal (y,0)) ⁻¹' ball (joinTangentialNormal (z.val,0)) (r z/4)
  have hO (z : K) : IsOpen (O z) := isOpen_ball.preimage continuous_actual_zeroNormal_embedding
  have hmem (z : K) : z.val ∈ O z := mem_ball_self (by linarith [hr z])
  obtain ⟨M,hM,hglobal⟩ := exists_uniform_ae_bound_of_compact_windows (volume : Measure (Space m)) K hK O hO hmem B hB
  have hγ : SmoothPositiveWeight D.carrier (fun x=>Real.exp (b x)) :=
    ⟨⟨⊤,subset_univ _,(Real.contDiff_exp.comp hb).contDiffOn⟩,fun x _=>Real.exp_pos (b x)⟩
  refine ⟨M,hM,?_⟩
  intro t ht ε L hε hL U H hH htrace hweak
  obtain ⟨bAux,O0,hbAux,hbcAux,hO0,hcl0,hweight,hsource⟩ :=
    exists_actual_source_affine_component_system D p hp (fun x=>Real.exp (b x)) hγ
      (f+t•h) (hf.add (hh.const_smul t))
  obtain ⟨W,B0,F0,hLow,hB0rep,hB0norm,hB0ell,hB0sym,hF0,hEquation⟩ :=
    hsource ε L hε hL H U hH htrace hweak
  have hfield (i : Fin (m+1)) : wkpBaseCoordinateCLM (partialDerivCLM i W)=
      derivCoordCLM i (⟨U-H,htrace⟩ : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) := by
    rw [native_first_field_base_eq_lower_coordinate,hLow]
    rfl
  have hfieldfun (i : Fin (m+1)) : baseRepresentative (partialDerivCLM i W)=
      fun x => derivCoordCLM i (⟨U-H,htrace⟩ : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) x := by
    change (wkpBaseCoordinateCLM (partialDerivCLM i W) : Space (m+1) → ℝ)=_
    rw [hfield i]
  choose V hVcore hRaw using fun i : Fin (m+1) =>
    exists_actual_compact_H1_chart_pullback A a θ hθtarget (partialDerivCLM i W)
  have hR (i : Fin (m+1)) : baseRepresentative (cutoffCLM θ (V i))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun y => θ.toFun y*derivCoordCLM i
          (⟨U-H,htrace⟩ : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) ((A.chart a).symm y) := by
    simpa only [hfieldfun i] using hRaw i
  refine ⟨W,V,hLow,hR,?_⟩
  intro i
  apply hglobal (fun y => trace m (cutoffCLM θ (V i)) y)
  · filter_upwards [WeightedCalderon.Extension.halfspace_Hilbert_trace_cutoff_ae θ (V i)] with y hy hn
    have hz : smoothBoundaryValue θ.toFun y=0 := image_eq_zero_of_notMem_tsupport hn
    change θ.toFun (joinTangentialNormal (y,0))=0 at hz
    rw [hy,hz,zero_mul]
  · intro z
    obtain ⟨Z,hZbase,hZtrace⟩ := hbuild z t ht ε L hε hL U H hH htrace hweak
    have hξβ : ∀ x ∈ tsupport (β z).toFun,(ξ z).toFun x=1 := by
      intro x hx
      apply hξone z x
      rw [hback z]
      apply ball_subset_closedBall
      exact (ball_subset_ball (by linarith [hr z])) (hβsupport z hx)
    have hθbound : ∀ y : Space m,|θ.toFun (joinTangentialNormal (y,0))|≤(1 : ℝ) := by
      intro y
      rw [abs_of_nonneg (hθrange _).1]
      exact (hθrange _).2
    have hzbase : baseRepresentative (Z i) =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun y => (ξ z).toFun y*derivCoordCLM i
          (⟨U-H,htrace⟩ : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) ((A.chart a).symm y) := hZbase i
    have hlocal := actual_trace_bound_of_component_window θ (ξ z) (β z)
      (fun y => derivCoordCLM i (⟨U-H,htrace⟩ : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
        ((A.chart a).symm y)) (cutoffCLM θ (V i)) (Z i) (hR i) hzbase hξβ 1 (B z)
        (by norm_num) hθbound (hZtrace i)
    filter_upwards [hlocal] with y hy hyO
    have hβvalue : (β z).toFun (joinTangentialNormal (y,0))=1 := hβone z _ (ball_subset_closedBall hyO)
    simpa only [one_mul] using hy hβvalue

end WeightedCalderon.CriticalRegularity
