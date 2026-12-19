module
public import ActualLocalLinearH2
public import ActualLinearTangentialCommutator
public import ActualLocalNativeStateCongruence
public import ActualH10LocalFiniteHigherState
import Mathlib.Tactic
/-! Original local scalar H10 law constructs one genuine H2 graph on a room
covering an arbitrary compact core. The SAME state, every first derivative,
the SAME undifferentiated scalar source and actual tangential zero traces
are retained. No C1 scalar reading, H2 certificate or derivative of f is input.
PDEAtlas Apache-2.0 principal H2, native cutoff/locality and the attributed
local H2 construction are reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem exists_actual_local_scalar_H2_state_near_compact
    (A : Fin n→Fin n→WkpSpaceOn n 1 ∞ (HalfSpace.upper n))
    (a : Fin n→Fin n→ℝ^n→ℝ) (C : Fin n→Fin n→NNReal)
    (hLip : ∀ i j,LipschitzWith (C i j) (a i j))
    (hRep : ∀ i j,(wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] a i j)
    {α : ℝ} (hA : AEUniformlyElliptic
      (fun i j => wkpBaseCoordinateCLM (A i j)) α) (hα : 0<α)
    (U : H10SpaceOn n (HalfSpace.upper n))
    (f : DerivLp n 2 (HalfSpace.upper n))
    (O : Set (ℝ^n)) (hO : IsOpen O)
    (hWeak : ∀ V : H10SpaceOn n (HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉O → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        U V=⟪f,baseCoordCLM V⟫_ℝ)
    (K : Set (ℝ^n)) (hK : IsCompact K) (hKO : K⊆O) :
    ∃ (V : Set (ℝ^n)) (ρ : 𝓓((⊤ : Opens (ℝ^n)),ℝ))
      (W : WkpSpaceOn n 2 2 (HalfSpace.upper n)),
      IsOpen V ∧ K⊆V ∧ V⊆O ∧ tsupport ρ.toFun⊆O ∧
      EqOn ρ.toFun (fun _ => 1) V ∧
      ∃ hTrace : lowerOrderCLM (by omega : 1≤2) W∈
          wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := HalfSpace.upper n),
        lowerOrderCLM (by omega : 1≤2) W=
          (cutoffH10 (HalfSpace.isOpen_upper (n := n)) ρ U : HkSpaceOn n 1 (HalfSpace.upper n)) ∧
        (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∈V →
          baseCoordCLM ⟨lowerOrderCLM (by omega : 1≤2) W,hTrace⟩ x=baseCoordCLM U x) ∧
        (∀ j,∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∈V →
          derivCoordCLM j ⟨lowerOrderCLM (by omega : 1≤2) W,hTrace⟩ x=derivCoordCLM j U x) ∧
        (∀ Z : H10SpaceOn n (HalfSpace.upper n),
          (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉V → baseCoordCLM Z x=0) →
          variableCoeffForm
            (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
            ⟨lowerOrderCLM (by omega : 1≤2) W,hTrace⟩ Z=⟪f,baseCoordCLM Z⟫_ℝ) ∧
        ∀ k : Fin n,k≠PDE.Common.lastIndex (n := n) →
          ∃ T : H10SpaceOn n (HalfSpace.upper n),
            (T : HkSpaceOn n 1 (HalfSpace.upper n))=partialDerivCLM k W := by
  let hUpper := HalfSpace.isOpen_upper (n := n)
  obtain ⟨χ,V,hχ,hχc,hχO,hV,hKV,hVO,hχOne,_hRange⟩ :=
    Extension.exists_cutoff_one_near_compact K O hK hO hKO
  let ρ : 𝓓((⊤ : Opens (ℝ^n)),ℝ) := ⟨χ,hχ,hχc,subset_univ _⟩
  have hVector : ∀ Z : H10SpaceOn n (HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉O → baseCoordCLM Z x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        U Z=(∑ i,⟪wkpBaseCoordinateCLM
          (0 : HkSpaceOn n 1 (HalfSpace.upper n)),derivCoordCLM i Z⟫_ℝ)+
          ⟪f,baseCoordCLM Z⟫_ℝ := by
    intro Z hZ
    simpa only [map_zero,inner_zero_left,Finset.sum_const_zero,zero_add] using hWeak Z hZ
  obtain ⟨W,hLow,_hWords⟩ := exists_actual_local_linear_cutoff_H2
    A a C hLip hRep hA hα U (fun _ => 0) f O hVector ρ hχO
  have hTrace : lowerOrderCLM (by omega : 1≤2) W∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := HalfSpace.upper n) := by
    rw [hLow]
    exact (cutoffH10 hUpper ρ U).property
  let W1 : H10SpaceOn n (HalfSpace.upper n) := ⟨lowerOrderCLM (by omega : 1≤2) W,hTrace⟩
  have hId : W1=cutoffH10 hUpper ρ U := Subtype.ext hLow
  have hCut : (baseCoordCLM (cutoffH10 hUpper ρ U) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] fun x => χ x*baseCoordCLM U x := by
    rw [baseCoordCLM_cutoffH10]
    have hmul := mulLpLeft_apply_ae
      (testFunctionLpTop (n := n) (Ω := HalfSpace.upper n) ρ) (baseCoordCLM U)
    filter_upwards [hmul,testFunctionLpTop_apply_ae (n := n)
      (Ω := HalfSpace.upper n) ρ] with x hx hρ
    simpa only [mulLpLeft_apply,hρ] using hx
  have hBase : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∈V →
      baseCoordCLM W1 x=baseCoordCLM U x := by
    rw [hId]
    filter_upwards [hCut] with x hx hxV
    exact hx.trans (by rw [hχOne hxV,one_mul])
  have hDeriv : ∀ j,∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∈V →
      derivCoordCLM j W1 x=derivCoordCLM j U x := by
    intro j
    filter_upwards [hBase,
      actual_native_H10_derivative_agree_where_base_agree hUpper.measurableSet W1 U j]
      with x hx hd hxV
    exact hd (hx hxV)
  have hLocal : ∀ Z : H10SpaceOn n (HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉V → baseCoordCLM Z x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        W1 Z=⟪f,baseCoordCLM Z⟫_ℝ := by
    intro Z hZ
    rw [actual_local_native_state_form_congr hUpper.measurableSet
      (fun i j => wkpBaseCoordinateCLM (A i j)) V W1 U Z hBase hZ]
    apply hWeak Z
    filter_upwards [hZ] with x hx hxO
    exact hx (fun hxV => hxO (hVO hxV))
  refine ⟨V,ρ,W,hV,hKV,hVO,hχO,hχOne,hTrace,hLow,hBase,hDeriv,hLocal,?_⟩
  intro k hk
  exact exists_actual_native_tangential_H2_derivative_H10 W hTrace k hk
end WeightedCalderon.CriticalRegularity
