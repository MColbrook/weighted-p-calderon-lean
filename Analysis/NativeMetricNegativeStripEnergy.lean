module
public import NativeMetricNegativeTesting
public import NativeNegativeStripEnergy
public import NativeNegativeMeasure

/-! Actual doubly truncated negative-strip energy with a matrix divergence load.
Only an upper native matrix bound, symmetry and positivity are global.
The true relative comparison ellipticity is used solely on the derivative strip.
The bounded vector is restricted to the actual lower set by a proved one-test
identity. Every forcing and lower-set factor is retained.
Attributed adaptation of NativeNegativeStripCaccioppoli and the actual metric
cutoff identity; new assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

theorem native_matrix_bilinear_upper_of_component_caps
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (Λ B : ℝ) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hA : ∀ i j,‖A i j‖ ≤ Λ) (Z : Fin n → DerivLp n 2 Ω)
    (hZ : ∀ i,‖Z i‖ ≤ B) :
    nativeMatrixBilinear A Z Z ≤ Λ*(n : ℝ)^2*B^2 := by
  have hentry (i j : Fin n) :
      ⟪multiplicationCoefficientOperator A i j (Z j),Z i⟫_ℝ ≤ Λ*B^2 := by
    change ⟪A i j • Z j,Z i⟫_ℝ ≤ _
    calc
      _ ≤ ‖A i j‖*‖Z j‖*‖Z i‖ := (le_abs_self _).trans (Lp.abs_inner_lpSMul_le _ _ _)
      _ ≤ Λ*B*B := by gcongr;exact hA i j;exact hZ j;exact hZ i
      _ = _ := by ring
  refine (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => hentry i j))).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem actual_metric_negative_strip_gradient_energy
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (u : WkpSpaceOn n 1 2 Ω) (θ ν μ : ℝ)
    (hθν : θ < ν) (hνμ : ν ≤ μ) (hμ : -1 ≤ μ)
    (A D : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hD : AEUniformlyElliptic D α)
    (hs : AESymmetricCoefficient A) (hp : AEPositiveSemidefiniteCoefficient A)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hA : ∀ i j,‖A i j‖ ≤ Λ)
    (hmatch : ∀ i j,∀ᵐ x ∂domainMeasure n Ω,
      0 < wkpBaseCoordinateCLM (u-wkpConstant θ) x → A i j x=D i j x)
    (V : Fin n → DerivLp n 2 Ω)
    (hEq : ∀ w : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
        -nativeMatrixBilinear A V (fun i => derivCoordCLM i w))
    (M : ℝ) (hM : 0 ≤ M)
    (hV : ∀ i,∀ᵐ x ∂domainMeasure n Ω,‖V i x‖ ≤ M)
    (hlower : ∀ᵐ x ∂domainMeasure n Ω,-1 ≤ wkpBaseCoordinateCLM u x)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω) :
    α*(∑ i : Fin n,‖(testFunctionLpTop (Ω := Ω) η •
      wkpCoordinateCLM (singleDerivIndex n i) (nativeNegativeStrip u ν μ) :
        DerivLp n 2 Ω)‖^2) ≤
      (4*Λ*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := Ω) η i‖)^2*(μ+1)^2+
        Λ*(n : ℝ)^2*‖testFunctionLpTop (Ω := Ω) η‖^2*M^2)*
          (domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < μ} := by
  obtain ⟨VE,hVE,hVEnorm,heq⟩ :=
    exists_actual_metric_negative_cutoff_equation A V u hEq M hM hV μ η hη
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i
  let T := nativeLowerTruncation u μ
  let t := wkpBaseCoordinateCLM T
  let e := (domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < μ}
  let m := e^(1/2 : ℝ)
  let v := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) T
  have he : 0 ≤ e := measureReal_nonneg
  have hm : 0 ≤ m := Real.rpow_nonneg he _
  have hsq : m^2=e := by
    dsimp only [m]
    rw [←Real.sqrt_eq_rpow,Real.sq_sqrt he]
  have hTail := native_lower_tail_norm_of_lower_bound u μ hμ hlower
  have hMetric := actual_cutoff_metric_vector_energy A hs hp VE T η v rfl heq
  have hStrip := native_negative_strip_energy_le u θ ν μ hθν hνμ A D hD hp hmatch q
  have hBY := native_matrix_derivative_tail_energy_upper A Λ hΛ hA d t
  have hZi (i : Fin n) : ‖(q • VE i : DerivLp n 2 Ω)‖ ≤ ‖q‖*M*m :=
    (Lp.norm_smul_le q (VE i)).trans
      ((mul_le_mul_of_nonneg_left (hVEnorm i) (norm_nonneg q)).trans_eq (by ring))
  have hBZ := native_matrix_bilinear_upper_of_component_caps A Λ (‖q‖*M*m)
    hΛ (by positivity) hA (fun i => (q • VE i : DerivLp n 2 Ω)) hZi
  have hBZ' : nativeMatrixBilinear A (fun i => (q • VE i : DerivLp n 2 Ω))
      (fun i => (q • VE i : DerivLp n 2 Ω)) ≤ Λ*(n : ℝ)^2*‖q‖^2*M^2*e := by
    exact hBZ.trans_eq (by rw [mul_pow,mul_pow,hsq];ring)
  have hFirst := mul_le_mul_of_nonneg_left hTail.2
    (by positivity : 0 ≤ 4*Λ*(∑ i : Fin n,‖d i‖)^2)
  have hCore := hStrip.trans hMetric
  apply hCore.trans
  calc
    4*nativeMatrixBilinear A (fun i => d i • t) (fun i => d i • t)+
        nativeMatrixBilinear A (fun i => (q • VE i : DerivLp n 2 Ω))
          (fun i => (q • VE i : DerivLp n 2 Ω)) ≤
      4*(Λ*(∑ i : Fin n,‖d i‖)^2*‖t‖^2)+Λ*(n : ℝ)^2*‖q‖^2*M^2*e :=
      add_le_add (mul_le_mul_of_nonneg_left hBY (by norm_num)) hBZ'
    _ = (4*Λ*(∑ i : Fin n,‖d i‖)^2)*‖t‖^2+Λ*(n : ℝ)^2*‖q‖^2*M^2*e := by ring
    _ ≤ (4*Λ*(∑ i : Fin n,‖d i‖)^2)*((μ+1)^2*e)+Λ*(n : ℝ)^2*‖q‖^2*M^2*e :=
      add_le_add hFirst le_rfl
    _ = _ := by dsimp only [d,q,e];ring

end WeightedCalderon.CriticalRegularity
