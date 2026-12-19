module
public import NonsymmetricH1CutoffEnergy
public import MatrixH10PlateauForm
public import PDE.Spaces.Sobolev.GraphSpace.Norms

/-! A genuine boundary-valid homogeneous Caccioppoli estimate measured
only by the L2 VALUE of the SAME state. The compact cutoff may cross the
physical boundary: the state and its squared-cutoff test are actual H10.
Coercivity and bounded native entries suffice; no symmetry, desired H1
observation, boundary continuity or regularity estimate is supplied.
This relative-image estimate is needed before constructing a smooth
Riesz point family for common-collar inverse differences. Reuse: actual
native cutoff Leibniz and the independently checked nonsymmetric energy
identity; imported PDEAtlas/Mathlib proofs retain attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension WeightedCalderon.CriticalRegularity
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

 theorem actual_homogeneous_H10_cutoff_L2_bound
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) :
    ∃ C : ℝ,0 < C ∧ ∀ u : H¹₀(Ω),
      variableCoeffForm (multiplicationCoefficientOperator A) u
        (cutoffH10 hΩ (squaredCutoff η) u) = 0 →
      ‖cutoffH10 hΩ η u‖ ≤ C*‖baseCoordCLM u‖ := by
  classical
  have halpha : 0 < α := hA.1
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d : Fin n → DerivLp n ∞ Ω := partialTestFunctionLpTop η
  let M := ∑ i : Fin n,∑ j : Fin n,‖A i j‖
  let D2 := ∑ i : Fin n,‖d i‖^2
  let K := (8*M^2+2*α^2)*D2
  let B := α^2*‖q‖^2+2*K+2*α^2*D2
  have hD2 : 0 ≤ D2 := by dsimp [D2];positivity
  have hK : 0 ≤ K := by dsimp [K];positivity
  have hB : 0 ≤ B := by dsimp [B];positivity
  refine ⟨Real.sqrt B/α+1,by positivity,?_⟩
  intro u hu
  let X : Fin n → DerivLp n 2 Ω := fun i => q • derivCoordCLM i u
  let Y : Fin n → DerivLp n 2 Ω := fun i => d i • baseCoordCLM u
  have hEq : nativeMatrixBilinear A
      (fun j => wkpCoordinateCLM (singleDerivIndex n j) (u : H¹(Ω)))
      (fun i => wkpCoordinateCLM (singleDerivIndex n i)
        (cutoffCLM (squaredCutoff η) (u : H¹(Ω)))) =
      -(∑ j : Fin n,⟪(0 : DerivLp n 2 Ω),wkpCoordinateCLM (singleDerivIndex n j)
        (cutoffCLM (squaredCutoff η) (u : H¹(Ω)))⟫_ℝ) := by
    simp only [inner_zero_left,Finset.sum_const_zero,neg_zero]
    exact hu
  have he := native_nonsymmetric_H1_cutoff_vector_energy A hA (fun _ => 0)
    (u : H¹(Ω)) η hEq
  have hz : (q • (0 : DerivLp n 2 Ω) : DerivLp n 2 Ω) = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm ((Lp.norm_smul_le q (0 : DerivLp n 2 Ω)).trans_eq (by simp)) (norm_nonneg _)
  have henergy : α^2*(∑ i : Fin n,‖X i‖^2) ≤
      (8*M^2+2*α^2)*(∑ i : Fin n,‖Y i‖^2) := by
    change α^2*(∑ i : Fin n,‖X i‖^2) ≤
      (8*M^2+2*α^2)*(∑ i : Fin n,‖Y i‖^2)+4*(∑ _j : Fin n,‖(q • (0 : DerivLp n 2 Ω) : DerivLp n 2 Ω)‖^2) at he
    simpa only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,mul_zero,add_zero] using he
  have hy : (∑ i : Fin n,‖Y i‖^2) ≤ D2*‖baseCoordCLM u‖^2 := by
    calc
      _ ≤ ∑ i : Fin n,‖d i‖^2*‖baseCoordCLM u‖^2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_smul_le (d i) (baseCoordCLM u)) 2).trans_eq (by ring)
      _ = _ := by dsimp [D2];rw [Finset.sum_mul]
  have hx : α^2*(∑ i : Fin n,‖X i‖^2) ≤ K*‖baseCoordCLM u‖^2 :=
    henergy.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by dsimp [K];ring))
  have hb : ‖baseCoordCLM (cutoffH10 hΩ η u)‖^2 ≤ ‖q‖^2*‖baseCoordCLM u‖^2 := by
    rw [baseCoordCLM_cutoffH10]
    exact (pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_smul_le q (baseCoordCLM u)) 2).trans_eq (by ring)
  have hd (i : Fin n) : ‖derivCoordCLM i (cutoffH10 hΩ η u)‖^2 ≤
      2*‖X i‖^2+2*‖Y i‖^2 := by
    rw [derivCoordCLM_cutoffH10]
    change ‖X i+Y i‖^2 ≤ _
    have ht := norm_add_le (X i) (Y i)
    have hs := sq_nonneg (‖X i‖-‖Y i‖)
    nlinarith only [sq_le_sq₀ (norm_nonneg (X i+Y i)) (by positivity : 0 ≤ ‖X i‖+‖Y i‖) |>.mpr ht,hs]
  have hn : ‖cutoffH10 hΩ η u‖^2 ≤ ‖q‖^2*‖baseCoordCLM u‖^2+
      2*(∑ i : Fin n,‖X i‖^2)+2*(∑ i : Fin n,‖Y i‖^2) := by
    have heq := ambient_norm_sq_eq_base_sq_add_sum_deriv_sq
      (((cutoffH10 hΩ η u : H¹₀(Ω)) : H¹(Ω)) : WkpAmbientOn n 1 2 Ω)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i
    change ‖cutoffH10 hΩ η u‖^2 =
      ‖baseCoordCLM (cutoffH10 hΩ η u)‖^2+
        ∑ i : Fin n,‖derivCoordCLM i (cutoffH10 hΩ η u)‖^2 at heq
    rw [heq]
    exact (add_le_add hb hsum).trans_eq (by simp only [Finset.sum_add_distrib,← Finset.mul_sum];ring)
  have hm := mul_le_mul_of_nonneg_left hn (sq_nonneg α)
  have hys := mul_le_mul_of_nonneg_left hy (sq_nonneg α)
  have hnorm : (α*‖cutoffH10 hΩ η u‖)^2 ≤ (Real.sqrt B*‖baseCoordCLM u‖)^2 := by
    simp only [mul_pow,Real.sq_sqrt hB]
    change α^2*‖cutoffH10 hΩ η u‖^2 ≤ B*‖baseCoordCLM u‖^2
    calc
      _ ≤ α^2*(‖q‖^2*‖baseCoordCLM u‖^2+
          2*(∑ i : Fin n,‖X i‖^2)+2*(∑ i : Fin n,‖Y i‖^2)) := hm
      _ = α^2*‖q‖^2*‖baseCoordCLM u‖^2+
          2*(α^2*(∑ i : Fin n,‖X i‖^2))+2*(α^2*(∑ i : Fin n,‖Y i‖^2)) := by ring
      _ ≤ α^2*‖q‖^2*‖baseCoordCLM u‖^2+
          2*(K*‖baseCoordCLM u‖^2)+2*(α^2*(D2*‖baseCoordCLM u‖^2)) := by gcongr
      _ = _ := by dsimp only [B];ring
  have hl : α*‖cutoffH10 hΩ η u‖ ≤ Real.sqrt B*‖baseCoordCLM u‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hnorm
  calc
    _ = (α*‖cutoffH10 hΩ η u‖)/α := by field_simp [hA.1.ne']
    _ ≤ (Real.sqrt B*‖baseCoordCLM u‖)/α := div_le_div_of_nonneg_right hl hA.1.le
    _ = (Real.sqrt B/α)*‖baseCoordCLM u‖ := by ring
    _ ≤ (Real.sqrt B/α+1)*‖baseCoordCLM u‖ := by gcongr;linarith

end WeightedCalderon.GreenSource
