module
public import ActualLocalHigherOrderCutoffEquation
public import NativeHigherTangentialH10
public import ActualNativeFiniteGraphLocality
/-! Genuine local higher-order graph gain. The original LOCAL equation and
known lower graph construct the exact supported cutoff forcing. The pinned
principal higher-order theorem then constructs the NEXT graph, preserving
the same state on the cutoff plateau. Codex AI; PDEAtlas Team Apache-2.0
cutoff/principal/tangential trace proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped Sobolev ENNReal Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem exists_actual_local_upper_higher_cutoff_graph
    (k : ℕ) (hk : 0<k)
    (A : Fin n→Fin n→W^{k+1,∞}(HalfSpace.upper n))
    (a : Fin n→Fin n→ℝ^n→ℝ)
    (C : Fin n→Fin n→NNReal)
    (haLip : ∀ i j,LipschitzWith (C i j) (a i j))
    (haRep : ∀ i j,(wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] a i j)
    {alpha : ℝ}
    (hA : AEUniformlyElliptic (n := n) (Ω := HalfSpace.upper n)
      (fun i j => wkpBaseCoordinateCLM (A i j)) alpha)
    (hnormal : 2≤k → NormalCoefficientCompactPerturbation k A)
    (F : W^{k,2}(HalfSpace.upper n))
    (U : W^{k+1,2}(HalfSpace.upper n))
    (hTrace : lowerOrderCLM (by omega : 1≤k+1) U∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule)
    (Sroom : Set (ℝ^n))
    (hLocal : ∀ V : H¹₀(HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
        x∉Sroom → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤k+1) U,hTrace⟩ V=
          inner ℝ (wkpBaseCoordinateCLM F) (baseCoordCLM V))
    (ρ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ))
    (hρS : tsupport ρ.toFun⊆Sroom) :
    ∃ (W : W^{k+2,2}(HalfSpace.upper n)) (G : W^{k,2}(HalfSpace.upper n)),
      (baseRepresentative W =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun x => ρ.toFun x*wkpBaseCoordinateCLM U x) ∧
      ((tsupport ρ.toFun).indicator (baseRepresentative G)
        =ᵐ[domainMeasure n (HalfSpace.upper n)] baseRepresentative G) ∧
      ∃ hW : lowerOrderCLM (by omega : 1≤k+2) W∈
          (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule,
        IsWeakDivergenceSolution
          (fun i j => wkpBaseCoordinateCLM (A i j)) (wkpBaseCoordinateCLM G)
          ⟨lowerOrderCLM (by omega : 1≤k+2) W,hW⟩ ∧
        ∀ (w : List (Fin n)) (hlen : w.length+1≤k+2),
          (∀ i∈w,i≠PDE.Common.lastIndex (n := n)) →
          derivativeWordCLM (n := n) (m := k+2) (r := 1) (p := 2)
            (Ω := HalfSpace.upper n) w hlen W∈
            (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
  obtain ⟨u,hu,G,hGs,hGu⟩ :=
    exists_actual_localized_weakDivergenceSolution_higher k hk
      (HalfSpace.isOpen_upper (n := n)) A F U hTrace Sroom hLocal ρ hρS
  obtain ⟨W,hW,hTang⟩ :=
    exists_native_upper_higher_graph_and_tangential_H10
      k A a C haLip haRep hA hnormal G u hGu
  have hLow : lowerOrderCLM (by omega : 1≤k+2) W=(u : H¹(HalfSpace.upper n)) := by
    apply WkpSpaceOn.ext_of_base_ae (HalfSpace.isOpen_upper (n := n))
    simpa only [baseRepresentative,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
      DerivIndex.castOrder_baseIndex]
      using hW
  have hWTrace : lowerOrderCLM (by omega : 1≤k+2) W∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
    rw [hLow]
    exact u.property
  have hSub : (⟨lowerOrderCLM (by omega : 1≤k+2) W,hWTrace⟩ :
      H¹₀(HalfSpace.upper n))=u := Subtype.ext hLow
  refine ⟨W,G,hW.trans hu,hGs,hWTrace,?_,hTang⟩
  rw [hSub]
  exact hGu

theorem actual_native_higher_cutoff_graph_on_plateau
    {k : ℕ} (U : W^{k+1,2}(HalfSpace.upper n))
    (W : W^{k+2,2}(HalfSpace.upper n))
    (ρ : ℝ^n→ℝ) (O : Set (ℝ^n)) (hO : IsOpen O)
    (hρ : EqOn ρ (fun _ => (1 : ℝ)) O)
    (hW : baseRepresentative W=ᵐ[domainMeasure n (HalfSpace.upper n)]
      fun x => ρ x*wkpBaseCoordinateCLM U x) :
    ∀ α : DerivIndex n (k+1),
      (wkpCoordinateCLM α (lowerOrderCLM (by omega : k+1≤k+2) W) : ℝ^n→ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] wkpCoordinateCLM α U := by
  let S := HalfSpace.upper n∩O
  have hS : IsOpen S := (HalfSpace.isOpen_upper (n := n)).inter hO
  have hBase : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      x∈S → wkpBaseCoordinateCLM
        (lowerOrderCLM (by omega : k+1≤k+2) W) x=wkpBaseCoordinateCLM U x := by
    filter_upwards [hW] with x hx hxs
    simpa only [wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,baseRepresentative,DerivIndex.castOrder_baseIndex,
      hρ hxs.2,one_mul] using hx
  exact actual_native_finite_coordinate_eq_on_open_room hS inter_subset_left
    (lowerOrderCLM (by omega : k+1≤k+2) W) U hBase

end WeightedCalderon.CriticalRegularity
