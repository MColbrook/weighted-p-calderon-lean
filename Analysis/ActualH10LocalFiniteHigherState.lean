module
public import ActualLocalScalarVectorHigherGraph
public import ActualFiniteLocalCutoffStateGraph
public import ActualLocalNativeStateCongruence
public import ActualNativeClassicalReadingBelowOrder
public import ActualLocalLinearH2
public import SourceExtension
/-! Genuine local higher STATE graph from ORIGINAL H10 data.
Two actually constructed cutoffs preserve the original state/law near
the ENTIRE supplied compact core. A real lower Ck scalar reading
constructs the lower Sobolev graph; true localized principal regularity
then constructs the NEXT graph. The SAME original local law and every
known lower classical jet are retained. No higher native graph, global
original PDE or desired state regularity is supplied. Codex AI;
attributed actual cutoff-state, native locality/principal and compact
smooth cutoff proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open SobolevSpace.CompactSupportLocalization
open scoped Sobolev ENNReal Distributions InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

private theorem cutoff_base_reading
    (ρ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ))
    (U : H¹₀(HalfSpace.upper n)) :
    (baseCoordCLM (cutoffH10 (HalfSpace.isOpen_upper (n := n)) ρ U) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun x => ρ.toFun x*baseCoordCLM U x := by
  rw [baseCoordCLM_cutoffH10]
  have hmul := mulLpLeft_apply_ae
    (testFunctionLpTop (n := n) (Ω := HalfSpace.upper n) ρ) (baseCoordCLM U)
  filter_upwards [hmul,testFunctionLpTop_apply_ae (n := n)
    (Ω := HalfSpace.upper n) ρ] with x hx hρ
  simpa only [mulLpLeft_apply,hρ] using hx

theorem exists_actual_H10_local_finite_higher_state
    (r : ℕ)
    (A : Fin n→Fin n→W^{r+1,∞}(HalfSpace.upper n))
    (a : Fin n→Fin n→ℝ^n→ℝ) (C : Fin n→Fin n→NNReal)
    (hLip : ∀ i j,LipschitzWith (C i j) (a i j))
    (hRep : ∀ i j,(wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] a i j)
    (c : ℝ) (hc : 0<c)
    (hEll : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (A i j)) c)
    (hAnnSmooth : ContDiff ℝ (r+1)
      (a (PDE.Common.lastIndex (n := n)) (PDE.Common.lastIndex (n := n))))
    (cnormal : ℝ)
    (hAnnCompact : HasCompactSupport (fun x =>
      a (PDE.Common.lastIndex (n := n)) (PDE.Common.lastIndex (n := n)) x-cnormal))
    (F : Fin n→W^{r+1,2}(HalfSpace.upper n))
    (U : H¹₀(HalfSpace.upper n))
    (O K : Set (ℝ^n)) (hO : IsOpen O) (hK : IsCompact K) (hKO : K⊆O)
    (θ : ℝ^n→ℝ) (hθ : ContDiff ℝ (r+1) θ)
    (hBase : (baseCoordCLM U : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] θ)
    (hLocal : ∀ V : H¹₀(HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉O → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        U V=∑ i,inner ℝ (wkpBaseCoordinateCLM (F i)) (derivCoordCLM i V)) :
    ∃ (V : Set (ℝ^n)) (W : W^{r+2,2}(HalfSpace.upper n)),
      IsOpen V ∧ K⊆V ∧ V⊆O ∧
      ∃ hTrace : lowerOrderCLM (by omega : 1≤r+2) W∈
          (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule,
        ((wkpBaseCoordinateCLM W : ℝ^n→ℝ)
          =ᵐ[domainMeasure n (HalfSpace.upper n∩V)] θ) ∧
        (∀ Z : H¹₀(HalfSpace.upper n),
          (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉V → baseCoordCLM Z x=0) →
          variableCoeffForm
            (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
            ⟨lowerOrderCLM (by omega : 1≤r+2) W,hTrace⟩ Z=
              ∑ i,inner ℝ (wkpBaseCoordinateCLM (F i)) (derivCoordCLM i Z)) ∧
        ∀ α : DerivIndex n (r+1),
          (wkpCoordinateCLM (DerivIndex.castOrder (by omega : r+1≤r+2) α) W : ℝ^n→ℝ)
            =ᵐ[domainMeasure n (HalfSpace.upper n∩V)]
              fun x => PDE.iteratedPartialDeriv (n := n) α.toList θ x := by
  let hUpper := HalfSpace.isOpen_upper (n := n)
  obtain ⟨χ1,V1,hχ1,hχ1c,hχ1O,hV1,hKV1,hV1O,hχ1One,_⟩ :=
    Extension.exists_cutoff_one_near_compact K O hK hO hKO
  let ρ1 : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ) :=
    ⟨χ1,hχ1,hχ1c,subset_univ _⟩
  have hBaseDom : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      x∈O → baseCoordCLM U x=θ x := by
    have hB := hUpper.inter hO
    have h := (ae_restrict_iff' hB.measurableSet).mp hBase
    filter_upwards [ae_restrict_of_ae h,ae_restrict_mem hUpper.measurableSet]
      with x hx hu hxO
    exact hx ⟨hu,hxO⟩
  obtain ⟨W0,hW0,hProd,hProdc,hJets0,hW0Base⟩ :=
    exists_actual_finite_cutoff_state_graph_of_local_scalar hUpper
      (by omega : 1≤r+1) U O θ hθ hBaseDom ρ1 hχ1O
  let U1 : H¹₀(HalfSpace.upper n) := cutoffH10 hUpper ρ1 U
  have hTrace0 : lowerOrderCLM (by omega : 1≤r+1) W0∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
    rw [hW0]
    exact U1.property
  have hState0 : (⟨lowerOrderCLM (by omega : 1≤r+1) W0,hTrace0⟩ :
      H¹₀(HalfSpace.upper n))=U1 := Subtype.ext hW0
  have hU1U : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      x∈V1 → baseCoordCLM U1 x=baseCoordCLM U x := by
    filter_upwards [cutoff_base_reading ρ1 U] with x hx hV
    rw [hx]
    change χ1 x*baseCoordCLM U x=baseCoordCLM U x
    rw [hχ1One hV,one_mul]
  have hLocal1 : ∀ V : H¹₀(HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉V1 → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        U1 V=∑ i,inner ℝ (wkpBaseCoordinateCLM (F i)) (derivCoordCLM i V) := by
    intro V hV
    rw [actual_local_native_state_form_congr hUpper.measurableSet
      (fun i j => wkpBaseCoordinateCLM (A i j)) V1 U1 U V hU1U hV]
    apply hLocal V
    filter_upwards [hV] with x hx hn
    exact hx (fun hv => hn (hV1O hv))
  obtain ⟨χ2,V2,hχ2,hχ2c,hχ2V1,hV2,hKV2,hV2V1,hχ2One,_⟩ :=
    Extension.exists_cutoff_one_near_compact K V1 hK hV1 hKV1
  let ρ2 : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ) :=
    ⟨χ2,hχ2,hχ2c,subset_univ _⟩
  have hHigher : ∃ (W : W^{r+2,2}(HalfSpace.upper n)),
      ∃ hTrace : lowerOrderCLM (by omega : 1≤r+2) W∈
          (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule,
        (baseRepresentative W=ᵐ[domainMeasure n (HalfSpace.upper n)]
          fun x => ρ2.toFun x*baseCoordCLM U1 x) := by
    cases r with
    | zero =>
      obtain ⟨W,hLow,hTang⟩ := exists_actual_local_linear_cutoff_H2
        A a C hLip hRep hEll hc U1 F 0 V1
        (fun Z hZ => by simpa only [inner_zero_left,add_zero] using! hLocal1 Z hZ)
        ρ2 hχ2V1
      have hTr : lowerOrderCLM (by omega : 1≤2) W∈
          (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
        rw [hLow]
        exact (cutoffH10 hUpper ρ2 U1).property
      have hBaseW : wkpBaseCoordinateCLM W=baseCoordCLM (cutoffH10 hUpper ρ2 U1) := by
        simpa only [wkpBaseCoordinateCLM_lowerOrderCLM] using!
          congrArg (fun v : H¹(HalfSpace.upper n) => wkpBaseCoordinateCLM v) hLow
      refine ⟨W,hTr,?_⟩
      rw [show baseRepresentative W=(wkpBaseCoordinateCLM W : ℝ^n→ℝ) from rfl,hBaseW]
      exact cutoff_base_reading ρ2 U1
    | succ s =>
      have hNormal : NormalCoefficientCompactPerturbation (s+1) A :=
        ⟨a (PDE.Common.lastIndex (n := n)) (PDE.Common.lastIndex (n := n)),
          cnormal,hAnnSmooth.of_le (by norm_cast;omega),hAnnCompact,hRep _ _⟩
      obtain ⟨W,G,hWB,hGS,hTr,hGW,hTang⟩ :=
        exists_actual_local_higher_graph_of_scalar_vector_forcing
          (s+1) (by omega) A a C hLip hRep hEll (fun _ => hNormal)
          F 0 W0 hTrace0 V1
          (by
            intro Z hZ
            rw [hState0]
            simpa only [map_zero,inner_zero_left,add_zero] using! hLocal1 Z hZ)
          ρ2 hχ2V1
      have hBase0 : wkpBaseCoordinateCLM W0=baseCoordCLM U1 := by
        simpa only [wkpBaseCoordinateCLM_lowerOrderCLM] using!
          congrArg (fun v : H¹(HalfSpace.upper n) => wkpBaseCoordinateCLM v) hW0
      refine ⟨W,hTr,?_⟩
      simpa only [hBase0] using! hWB
  obtain ⟨W,hTrace,hWB⟩ := hHigher
  let UW : H¹₀(HalfSpace.upper n) :=
    ⟨lowerOrderCLM (by omega : 1≤r+2) W,hTrace⟩
  have hWU : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      x∈V2 → baseCoordCLM UW x=baseCoordCLM U x := by
    filter_upwards [hWB,hU1U] with x hw hu hx
    have hBaseW : baseCoordCLM UW x=baseRepresentative W x := by
      simp only [UW,baseCoordCLM_apply,wkpBaseCoordinateCLM_apply,
        lowerOrderCLM_apply,DerivIndex.castOrder_baseIndex,baseRepresentative]
    rw [hBaseW,hw]
    change χ2 x*baseCoordCLM U1 x=baseCoordCLM U x
    rw [hχ2One hx,one_mul]
    exact hu (hV2V1 hx)
  have hWRead : (wkpBaseCoordinateCLM W : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩V2)] θ := by
    have hMeasure : domainMeasure n (HalfSpace.upper n∩V2)≤
        domainMeasure n (HalfSpace.upper n) := domainMeasure_le inter_subset_left
    filter_upwards [hWU.filter_mono (ae_mono hMeasure),
      hBaseDom.filter_mono (ae_mono hMeasure),
      ae_restrict_mem (hUpper.inter hV2).measurableSet] with x hw hb hx
    have ht := (hw hx.2).trans (hb (hV1O (hV2V1 hx.2)))
    simpa only [UW,baseCoordCLM_apply,wkpBaseCoordinateCLM_apply,
      lowerOrderCLM_apply,DerivIndex.castOrder_baseIndex] using! ht
  refine ⟨V2,W,hV2,hKV2,hV2V1.trans hV1O,hTrace,hWRead,?_,?_⟩
  · intro Z hZ
    rw [actual_local_native_state_form_congr hUpper.measurableSet
      (fun i j => wkpBaseCoordinateCLM (A i j)) V2 UW U Z hWU hZ]
    apply hLocal Z
    filter_upwards [hZ] with x hx hn
    exact hx (fun hv => hn (hV1O (hV2V1 hv)))
  · exact actual_native_classical_reading_below_order (hUpper.inter hV2)
      inter_subset_left (by omega : r+1≤r+2) W θ hθ hWRead

end WeightedCalderon.CriticalRegularity
