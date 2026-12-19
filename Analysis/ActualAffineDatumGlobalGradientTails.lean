module
public import ActualAffineDatumFullChartComponentTrace
public import SourceUniformGradientTails
/-! A single actual signed-tail level before the entire affine smooth datum segment. The finite genuine atlas and cover are fixed first; actual native zero-trace gluing is unchanged. Codex AI adapts the attributed analytic source-tail proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary.C1ExtensionAtlas.DerivedCutoffs
open SobolevSpace.Extension.C1.BoundaryPiece SobolevSpace.Trace.HalfSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Extension
open scoped ENNReal NNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_uniform_affine_global_signed_gradient_tails {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f h b : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (hb : ContDiff ℝ ∞ b) :
    ∃ A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))),
      (∀ a,ContDiff ℝ ∞ (A.chart a)) ∧ (∀ a,ContDiff ℝ ∞ (A.chart a).symm) ∧
      ∃ k : ℝ,0 < k ∧ ∀ t : ℝ,|t|≤1 → ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] (f+t•h) →
      ∀ htrace : U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))),
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U-H ∧
        ∀ i : Fin (m+1),
          actualPhysicalUpperTail A k (partialDerivCLM i W) ∈
            (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule ∧
          actualPhysicalUpperTail A k (-partialDerivCLM i W) ∈
            (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule := by
  classical
  obtain ⟨A,hA,hAi⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  have hperChart (a : Fin A.N) := exists_actual_uniform_affine_full_chart_component_traces
    D p hp f h b hf hh hb A a (hA a) (hAi a) (targetSupportCutoff a)
      (tsupport_targetSupportCutoff_subset_target a) (targetSupportCutoff_mem_Icc a)
  choose C hC hbuild using hperChart
  let k : ℝ := 1+∑ a : Fin A.N,C a
  have hk : 0 < k := by
    have hs : 0 ≤ ∑ a : Fin A.N,C a := Finset.sum_nonneg fun a _ => (hC a).le
    dsimp [k]
    linarith
  have hCk (a : Fin A.N) : C a ≤ k := by
    have hs : C a ≤ ∑ a : Fin A.N,C a :=
      Finset.single_le_sum (fun b _ => (hC b).le) (Finset.mem_univ a)
    dsimp [k]
    linarith
  have hγ : SmoothPositiveWeight D.carrier (fun x=>Real.exp (b x)) :=
    ⟨⟨⊤,subset_univ _,(Real.contDiff_exp.comp hb).contDiffOn⟩,fun x _=>Real.exp_pos (b x)⟩
  refine ⟨A,hA,hAi,k,hk,?_⟩
  intro t ht ε L hε hL U H hH htrace hweak
  obtain ⟨bAux,O,hbAux,hbcAux,hO,hcl,hweight,hsource⟩ :=
    exists_actual_source_affine_component_system D p hp (fun x=>Real.exp (b x)) hγ
      (f+t•h) (hf.add (hh.const_smul t))
  obtain ⟨W,B,F,hLow,hBrep,hBnorm,hBell,hBsym,hF,hEquation⟩ :=
    hsource ε L hε hL H U hH htrace hweak
  have hfield (i : Fin (m+1)) : wkpBaseCoordinateCLM (partialDerivCLM i W)=
      derivCoordCLM i (⟨U-H,htrace⟩ : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) := by
    rw [native_first_field_base_eq_lower_coordinate,hLow]
    rfl
  have hfieldfun (i : Fin (m+1)) : baseRepresentative (partialDerivCLM i W)=
      fun x => derivCoordCLM i (⟨U-H,htrace⟩ : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) x := by
    change (wkpBaseCoordinateCLM (partialDerivCLM i W) : Space (m+1) → ℝ)=_
    rw [hfield i]
  have hflats (i : Fin (m+1)) (a : Fin A.N) :
      flattenCLM (p := (2 : ENNReal)) a (actualPhysicalUpperTail A k (partialDerivCLM i W)) ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule ∧
      flattenCLM (p := (2 : ENNReal)) a (actualPhysicalUpperTail A k (-partialDerivCLM i W)) ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
    obtain ⟨W0,V,hLow0,hV,hTrace⟩ := hbuild a t ht ε L hε hL U H hH htrace hweak
    let R := cutoffCLM (targetSupportCutoff a) (V i)
    have hRwhole : baseRepresentative R
        =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun y => (targetSupportCutoff a).toFun y*baseRepresentative (partialDerivCLM i W) ((A.chart a).symm y) := by
      simpa only [hfieldfun i] using hV i
    have hRcore : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y ∈ boundarySupportInTarget a →
          baseRepresentative R y=baseRepresentative (partialDerivCLM i W) ((A.chart a).symm y) := by
      filter_upwards [hRwhole] with y hy hyK
      rw [hy,targetSupportCutoff_eq_one_on_boundarySupportInTarget a y hyK,one_mul]
    have hRtrace : ∀ᵐ y : Space m,|trace m R y|≤k :=
      (hTrace i).mono fun y hy => hy.trans (hCk a)
    refine ⟨actual_atlas_flatten_upperTail_mem_H10 A a (hAi a) (partialDerivCLM i W) R k hk.le hRcore ?_,
      actual_atlas_flatten_negative_upperTail_mem_H10 A a (hAi a) (partialDerivCLM i W) R k hk.le hRcore hRtrace⟩
    exact hRtrace.mono fun y hy => (le_abs_self _).trans hy
  refine ⟨W,hLow,?_⟩
  intro i
  exact ⟨mem_Wkp0_of_all_flatten_mem_Wkp0 (by norm_num) (actualPhysicalUpperTail A k (partialDerivCLM i W))
      (fun a => (hflats i a).1),
    mem_Wkp0_of_all_flatten_mem_Wkp0 (by norm_num) (actualPhysicalUpperTail A k (-partialDerivCLM i W))
      (fun a => (hflats i a).2)⟩

end WeightedCalderon.CriticalRegularity
