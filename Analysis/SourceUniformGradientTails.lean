module

public import SourceUniformChartComponentTrace
public import AtlasFlattenSigned
public import NativeAtlasZeroTraceGluing

/-!
# Actual source-uniform global signed gradient tails

The genuine smooth source boundary constructs one finite smooth operational
atlas. Its canonical target cutoffs receive the previously constructed full
compact-chart component trace bounds. ONE finite level is selected BEFORE
all epsilon,L and every already chosen original-gamma native weak Dirichlet
state. Actual physical H2 is constructed for the SAME affine difference.
Every ACTUAL atlas flatten of each positive and negative derivative tail
is identified with a true compact cutoff of a halfspace tail and proved H10;
the genuine finite-atlas partition/return maps then prove global physical
H10 membership. No assumed global gradient band, chart coverage, trace,
flatten identification, H2 graph or test-admissibility certificate appears.
No positivity of the original atlas partition is assumed.
Reuse PDEAtlas Team Apache-2.0 actual smooth-atlas, native Sobolev/trace and
cutoff proofs; the attributed actual native atlas W0 gluing assembly of
Codex AI. New source construction: Codex AI.
-/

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

 theorem exists_actual_source_uniform_global_signed_gradient_tails {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))),
      (∀ a,ContDiff ℝ ∞ (A.chart a)) ∧ (∀ a,ContDiff ℝ ∞ (A.chart a).symm) ∧
      ∃ k : ℝ,0 < k ∧ ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
      ∀ htrace : U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))),
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p γ ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p γ ε L U Z x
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
  have hperChart (a : Fin A.N) := exists_actual_uniform_full_chart_component_traces
    D p hp γ hγ f hf A a (hA a) (hAi a) (targetSupportCutoff a)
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
  obtain ⟨b,O,hb,hbc,hO,hcl,hweight,hsource⟩ :=
    exists_actual_source_affine_component_system D p hp γ hγ f hf
  refine ⟨A,hA,hAi,k,hk,?_⟩
  intro ε L hε hL U H hH htrace hweak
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
    obtain ⟨W0,V,hLow0,hV,hTrace⟩ := hbuild a ε L hε hL U H hH htrace hweak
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
