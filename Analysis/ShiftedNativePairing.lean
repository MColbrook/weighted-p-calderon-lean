module
public import ShiftedHalfspaceH2

/-! Actual translated nonlinear flux pairings in the native H10 graph.
The genuine L2 coordinates are constructed, rather than supplied as a flux
certificate. Their true finite-dimensional Hilbert pairing is the literal
integral against every actual H10 weak gradient. Assembly: Codex AI,
reusing pinned Mathlib L2 inner products and PDEAtlas native gradient rows.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem actualShiftedFluxCoordinate_integrable_pairing {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : ℝ≥0) (hK : LipschitzWith K J)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : Continuous g)
    (u v : H10SpaceOn n Ω) :
    Integrable (fun x => ⟪J (wkpGradientCLM (u : WkpSpaceOn n 1 2 Ω) x+g x)-J (g x),
      wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
      (∑ i,⟪actualShiftedFluxCoordinate Ω J K hK g hg u i,derivCoordCLM i v⟫_ℝ)=
        ∫ x,⟪J (wkpGradientCLM (u : WkpSpaceOn n 1 2 Ω) x+g x)-J (g x),
          wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω := by
  let q := actualShiftedFluxCoordinate Ω J K hK g hg u
  let Q := Lp.euclideanTuple q
  have hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      fun x => J (wkpGradientCLM (u : WkpSpaceOn n 1 2 Ω) x+g x)-J (g x) := by
    have hq := ae_all_iff.mpr fun i => actualShiftedFluxCoordinate_ae Ω J K hK g hg u i
    filter_upwards [Lp.euclideanTuple_apply_ae q,hq] with x hx hqx
    apply PiLp.ext
    intro i
    rw [hx i,hqx i]
    rfl
  have hdensity : (fun x => ⟪Q x,wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ⟪J (wkpGradientCLM (u : WkpSpaceOn n 1 2 Ω) x+g x)-J (g x),
        wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ := by
    filter_upwards [hQ] with x hx
    rw [hx]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) Q (wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω))).congr hdensity,?_⟩
  calc
    _=⟪Q,wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω)⟫_ℝ := by
      change (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=
        ⟪Lp.euclideanTuple q,Lp.euclideanTuple (fun i => derivCoordCLM i v)⟫_ℝ
      rw [Lp.inner_euclideanTuple]
    _=∫ x,⟪Q x,wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω := by rw [L2.inner_def]
    _=_ := integral_congr_ae hdensity

theorem actualShiftedFluxCoordinate_equation_of_integral {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : ℝ≥0) (hK : LipschitzWith K J)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : Continuous g)
    (u : H10SpaceOn n Ω) (f : DerivLp n 2 Ω)
    (heq : ∀ v : H10SpaceOn n Ω,
      (∫ x,⟪J (wkpGradientCLM (u : WkpSpaceOn n 1 2 Ω) x+g x)-J (g x),
        wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
          ∫ x,f x*wkpBaseCoordinateCLM (v : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω) :
    ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪actualShiftedFluxCoordinate Ω J K hK g hg u i,derivCoordCLM i v⟫_ℝ)=
        ⟪f,baseCoordCLM v⟫_ℝ := by
  intro v
  rw [(actualShiftedFluxCoordinate_integrable_pairing Ω J K hK g hg u v).2,heq v,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [Real.inner_apply,wkpBaseCoordinateCLM_apply,baseCoordCLM_apply]

end WeightedCalderon.Extension
