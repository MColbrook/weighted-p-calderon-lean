module
public import MatrixH10PlateauForm
public import GlobalTensorHigherRegularity
public import HigherCutoffActualState
public import CutoffZeroLoad
public import SourceExtension

/-! Actual all-order boundary regularity of a smooth SPD matrix inverse
away from its L2 source, including boundary-reaching source supports.
Genuine nested cutoffs, weak plateau locality and actual weak-product
commutator graphs discharge every induction step. No higher Sobolev
membership or forcing graph is an input to the final inverse theorem.
The generic homogeneous-state theorem uses its literal localized PDE.
Reuse: attributed PDEAtlas boundary H2/higher regularity and actual weak
commutator proofs, following the accepted SingularCollarAllOrders scheme
by Codex AI. New matrix assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal Sobolev InnerProductSpace Distributions Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

 theorem smoothTensor_base_matrix_eq
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) (k l : ℕ) :
    (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG k i j)) =
      (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG l i j)) := by
  funext i j
  apply Lp.ext
  exact (globalSmoothTensorGraph_base_ae D G hG k i j).trans
    (globalSmoothTensorGraph_base_ae D G hG l i j).symm

 theorem smoothMatrix_homogeneous_collar_all_orders
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) (V : Set (Space (m+1))) (hV : IsOpen V)
    (u : H¹₀((D.carrier : Set (Space (m+1)))))
    (hlocal : ∀ (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),tsupport σ.toFun ⊆ V →
      ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
        variableCoeffForm (multiplicationCoefficientOperator
          (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j))) u
          (cutoffH10 D.carrier.isOpen σ v) = 0)
    (q : ℕ) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun ⊆ V) :
    ∃ U : W^{q,2}((D.carrier : Set (Space (m+1)))),wkpBaseCoordinateCLM U =
      baseCoordCLM (cutoffH10 D.carrier.isOpen ρ u) := by
  have hall : ∀ j : ℕ,∀ (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),tsupport σ.toFun ⊆ V →
      ∃ U : W^{j+1,2}((D.carrier : Set (Space (m+1)))),wkpBaseCoordinateCLM U =
        baseCoordCLM (cutoffH10 D.carrier.isOpen σ u) := by
    intro j
    induction j with
    | zero =>
        intro σ hσ
        exact ⟨(cutoffH10 D.carrier.isOpen σ u).val,rfl⟩
    | succ j ih =>
        intro σ hσ
        by_cases hj : j = 0
        · subst j
          have hu (v : H¹₀((D.carrier : Set (Space (m+1))))) :
              (∑ i : Fin (m+1),∑ l : Fin (m+1),inner ℝ
                (((globalSmoothTensorGraph D G hG 1 i l : WkpAmbientOn (m+1) 1 ∞
                  (D.carrier : Set (Space (m+1)))) (baseIndex (m+1) 1) :
                    DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1)))) • derivCoordCLM l u)
                (derivCoordCLM i (cutoffH10 D.carrier.isOpen σ v))) =
                inner ℝ (0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
                  (baseCoordCLM (cutoffH10 D.carrier.isOpen σ v)) := by
            simpa only [variableCoeffForm_apply,multiplicationCoefficientOperator_apply,wkpBaseCoordinateCLM_apply,
              inner_zero_left] using hlocal σ hσ v
          obtain ⟨g,hg,hs,hweak⟩ := exists_actual_cutoff_commutator D.carrier.isOpen
            (globalSmoothTensorGraph D G hG 1) u 0 σ hu
          exact globalSmoothTensor_exists_H2 D G hG g _ hweak
        · obtain ⟨χ,W,hχ,hχc,hχV,hW,hσW,hWV,hχone,_hχrange⟩ :=
            WeightedCalderon.Extension.exists_cutoff_one_near_compact
              (tsupport σ.toFun) V σ.hasCompactSupport hV hσ
          let ζ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨χ,hχ,hχc,subset_univ _⟩
          have hζ : tsupport ζ.toFun ⊆ V := hχV
          obtain ⟨U,hU⟩ := ih ζ hζ
          let A := globalSmoothTensorGraph D G hG (j+1)
          let B := fun i l => wkpBaseCoordinateCLM (A i l)
          have hB : B = fun i l => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i l) :=
            smoothTensor_base_matrix_eq D G hG (j+1) 1
          have hFzero : ((0 : W^{j,2}((D.carrier : Set (Space (m+1))))) :
              WkpAmbientOn (m+1) j 2 (D.carrier : Set (Space (m+1)))) (baseIndex (m+1) j) =
                (0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) := by
            change wkpBaseCoordinateCLM (0 : W^{j,2}((D.carrier : Set (Space (m+1))))) = 0
            exact map_zero _
          have hu (v : H¹₀((D.carrier : Set (Space (m+1))))) :
              (∑ i : Fin (m+1),∑ l : Fin (m+1),inner ℝ
                (((A i l : WkpAmbientOn (m+1) (j+1) ∞
                  (D.carrier : Set (Space (m+1)))) (baseIndex (m+1) (j+1)) :
                    DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1)))) •
                    derivCoordCLM l (cutoffH10 D.carrier.isOpen ζ u))
                (derivCoordCLM i (cutoffH10 D.carrier.isOpen σ v))) =
                inner ℝ (((0 : W^{j,2}((D.carrier : Set (Space (m+1))))) :
                  WkpAmbientOn (m+1) j 2 (D.carrier : Set (Space (m+1)))) (baseIndex (m+1) j))
                  (baseCoordCLM (cutoffH10 D.carrier.isOpen σ v)) := by
            rw [hFzero,inner_zero_left]
            change variableCoeffForm (multiplicationCoefficientOperator B)
              (cutoffH10 D.carrier.isOpen ζ u) (cutoffH10 D.carrier.isOpen σ v) = 0
            calc
              _ = variableCoeffForm (multiplicationCoefficientOperator B) u
                    (cutoffH10 D.carrier.isOpen σ v) :=
                native_cutoff_form_agrees_on_plateau D.carrier.isOpen B ζ σ W hW hχone hσW u v
              _ = 0 := by rw [hB];exact hlocal σ (hσW.trans hWV) v
          obtain ⟨forcing,hs,hweak⟩ := exists_actual_supported_higher_commutator
            D.carrier.isOpen j (Nat.pos_of_ne_zero hj) A 0 U
              (cutoffH10 D.carrier.isOpen ζ u) hU σ hu
          have hn : cutoffH10 D.carrier.isOpen σ (cutoffH10 D.carrier.isOpen ζ u) =
              cutoffH10 D.carrier.isOpen σ u :=
            cutoffH10_nested_of_eq_one D.carrier.isOpen ζ σ (fun x hx => hχone (hσW hx)) u
          rw [hn] at hweak
          exact globalSmoothTensor_exists_higher D G hG j forcing _ hweak
  cases q with
  | zero =>
      let v := cutoffH10 D.carrier.isOpen ρ u
      refine ⟨lowerOrderCLM (n := m+1) (k := 0) (m := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) (by omega) v.val,?_⟩
      rw [wkpBaseCoordinateCLM_lowerOrderCLM]
      rfl
  | succ q => exact hall q ρ hρ

 theorem smoothMatrix_source_collar_all_orders
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) {α : ℝ}
    (hA : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j)) α)
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hF : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),x ∈ V → F x = 0)
    (q : ℕ) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun ⊆ V) :
    ∃ U : W^{q,2}((D.carrier : Set (Space (m+1)))),wkpBaseCoordinateCLM U =
      baseCoordCLM (cutoffH10 D.carrier.isOpen ρ
        (matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
          (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j)) hA F)) := by
  apply smoothMatrix_homogeneous_collar_all_orders D G hG V hV _ ?_ q ρ hρ
  intro σ hσ v
  exact (matrixDirichletSource_weak (Nat.zero_lt_succ m) D.bounded
    (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j)) hA F
    (cutoffH10 D.carrier.isOpen σ v)).trans
      (cutoff_load_eq_zero D.carrier.isOpen V σ hσ F hF v)

end WeightedCalderon.GreenSource
