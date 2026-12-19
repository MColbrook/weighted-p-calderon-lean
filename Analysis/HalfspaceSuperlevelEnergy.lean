module
public import HalfspaceSuperlevelLoad
public import FiniteSetL2Load

/-! True superlevel-measure boundary energy for a full vector L2 load.
Only the actual hard-tail H10 test is used to restrict the load; no altered
all-test PDE is asserted. The ambient halfspace has infinite volume. The
measure estimate therefore uses only the genuine finite-measure cutoff
support set and the actual L2 integral norm, without a finite-halfspace
instance. No continuity of the unknown or derivative bound on the load.
Reuse: attributed actual tail/trace/native matrix proof in the imports;
indicator support argument adapted from BoundaryDivergenceTest, with the
finite-support generalization proved in FiniteSetL2Load.
New proof assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem halfspace_trace_upper_superlevel_vector_energy {m : ℕ}
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    {α : ℝ} (hB : AEUniformlyElliptic B α) (hSym : AESymmetricCoefficient B)
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hEq : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) U v = -(∑ j,⟪F j,derivCoordCLM j v⟫))
    (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    let T := halfspaceUpperTailState k hk U
    let c : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let X := fun i : Fin (m+1) => c • wkpCoordinateCLM (singleDerivIndex (m+1) i) T
    let Y := fun i : Fin (m+1) => partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤ 8*α*WeightedCalderon.CriticalRegularity.nativeMatrixBilinear B Y Y+
      12*(∑ j,‖(c • halfspaceSuperlevelLoad k U (F j) :
        DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2)+2*α^2*(∑ j,‖Y j‖^2) := by
  let T := halfspaceUpperTailState k hk U
  let v := halfspaceTraceUpperCutoffTest η k hk U htrace
  have hp : (∑ j,⟪F j,derivCoordCLM j v⟫) =
      ∑ j,⟪halfspaceSuperlevelLoad k U (F j),derivCoordCLM j v⟫ := by
    apply Finset.sum_congr rfl
    intro j _
    exact halfspace_upper_test_inner_superlevel U k hk (F j) (squaredCutoff η) v rfl j
  have heq : interiorVariableCoeffForm (multiplicationCoefficientOperator B) T v =
      -(∑ j,⟪halfspaceSuperlevelLoad k U (F j),derivCoordCLM j v⟫) :=
    ((halfspace_trace_upper_cutoff_form_eq B U k hk htrace η).symm.trans (hEq v)).trans
      (congrArg (fun t : ℝ => -t) hp)
  exact atlasFree_cutoff_vector_divergence_energy B hB hSym
    (fun j => halfspaceSuperlevelLoad k U (F j)) T η v rfl heq

 theorem halfspace_cutoff_superlevel_load_norm_sq_le {m : ℕ}
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),‖F x‖ ≤ M)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1)
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞)
    (hηE : tsupport η.toFun ⊆ E) :
    ‖(testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η • halfspaceSuperlevelLoad k U F :
      DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2 ≤
      M^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM U x}) := by
  let μ := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let S := E ∩ {x | k < wkpBaseCoordinateCLM U x}
  let G := halfspaceSuperlevelLoad k U F
  let Y : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η • G
  have hS : MeasurableSet S := hE.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hμS : μ S ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (show S ⊆ E from inter_subset_left))
      (lt_top_iff_ne_top.mpr hμE)).ne
  have hy : (Y : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[μ] fun x => η x*G x := by
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal))
      (testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η) G,
      testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η] with x hx hq
    exact hx.trans (congrArg (·*G x) hq)
  have hb : ∀ᵐ x ∂μ,‖Y x‖ ≤ M := by
    filter_upwards [hy,halfspaceSuperlevelLoad_ae k U F,hF] with x hx hg hf
    rw [hx,hg,norm_mul]
    have hηnorm : ‖η x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (hη x).1]
      exact (hη x).2
    by_cases h : k < wkpBaseCoordinateCLM U x
    · rw [ite_eq_left h]
      exact (mul_le_mul hηnorm hf (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    · simp only [ite_eq_right h,norm_zero,mul_zero]
      exact hM
  have hs : (Y : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[μ] S.indicator Y := by
    filter_upwards [hy,halfspaceSuperlevelLoad_ae k U F] with x hx hg
    change G x = (if k < wkpBaseCoordinateCLM U x then F x else 0) at hg
    by_cases h : x ∈ S
    · exact (indicator_of_mem h Y).symm
    · have hz : Y x = 0 := by
        by_cases he : x ∈ E
        · have hn : ¬k < wkpBaseCoordinateCLM U x := fun ht => h ⟨he,ht⟩
          simp only [hx,hg,ite_eq_right hn,mul_zero]
        · have hq : η x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => he (hηE ht))
          simp only [hx,hq,zero_mul]
      rw [indicator_of_notMem h,hz]
  exact L2_supported_norm_sq_le_of_finite μ Y S hS hμS M hM hb hs

 theorem halfspace_trace_upper_vector_measure_energy {m : ℕ}
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    {α : ℝ} (hB : AEUniformlyElliptic B α) (hSym : AESymmetricCoefficient B)
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hEq : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) U v = -(∑ j,⟪F j,derivCoordCLM j v⟫))
    (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1)
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞)
    (hηE : tsupport η.toFun ⊆ E)
    (M : Fin (m+1) → ℝ) (hM : ∀ j,0 ≤ M j)
    (hF : ∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),‖F j x‖ ≤ M j) :
    let T := halfspaceUpperTailState k hk U
    let c : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let X := fun i : Fin (m+1) => c • wkpCoordinateCLM (singleDerivIndex (m+1) i) T
    let Y := fun i : Fin (m+1) => partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤ 8*α*WeightedCalderon.CriticalRegularity.nativeMatrixBilinear B Y Y+
      12*(∑ j,(M j)^2)*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM U x})+2*α^2*(∑ j,‖Y j‖^2) := by
  have he := halfspace_trace_upper_superlevel_vector_energy B hB hSym F U hEq k hk htrace η
  have hs : (∑ j,‖(testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
      halfspaceSuperlevelLoad k U (F j) : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2) ≤
      (∑ j,(M j)^2)*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM U x}) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      halfspace_cutoff_superlevel_load_norm_sq_le (F j) U k (M j) (hM j) (hF j) η hη E hE hμE hηE
  dsimp only at he ⊢
  linarith only [he,hs]

end WeightedCalderon.Extension
