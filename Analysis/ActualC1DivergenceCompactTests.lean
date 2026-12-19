module
public import SmoothClosureW1p
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
/-! A genuinely C1 local vector field with zero classical divergence
annihilates every actual compact smooth gradient test. All products
are proved integrable. This is independent of any Holder or Banach
parameter model. Codex AI, reusing EllipticPdes classical weak
derivatives and the project's actual compact-test pairing. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

theorem actual_C1_divergence_zero_compact_tests {n : ℕ}
    (Omega : TopologicalSpace.Opens (Space n))
    (Q : Space n → Space n) (hQ : ContDiffOn ℝ 1 Q (Omega : Set (Space n)))
    (hDiv : ∀ x∈(Omega : Set (Space n)),PDE.divergence Q x=0) :
    ∀ phi : SmoothTest Omega,
      (∫ x : Space n,⟪Q x,gradient (phi : Space n → ℝ) x⟫_ℝ)=0 := by
  intro phi
  have hQi (i : Fin n) : ContDiffOn ℝ 1 (fun x => Q x i) (Omega : Set (Space n)) := by
    simpa only [Function.comp_def,waveCoordinate_apply] using!
      (waveCoordinate i).contDiff.comp_contDiffOn hQ
  have hDi (i : Fin n) : ContinuousOn
      (fun x => PDE.partialDeriv i (fun y => Q y i) x) (Omega : Set (Space n)) := by
    exact ((hQi i).continuousOn_fderiv_of_isOpen Omega.isOpen (by norm_num)).clm_apply
      continuousOn_const
  have hLeft (i : Fin n) : Integrable
      (fun x => Q x i*PDE.partialDeriv i (phi : Space n → ℝ) x) volume := by
    have h := functionPairing_integrable_on_domain _ (hQi i).continuousOn
      (coordinateTestDerivative i phi)
    simpa only [functionPairing,coordinateTestDerivative_apply,derivative_apply,
      PDE.partialDeriv,EuclideanSpace.basisFun_apply] using! h
  have hRight (i : Fin n) : Integrable
      (fun x => PDE.partialDeriv i (fun y => Q y i) x*phi x) volume :=
    functionPairing_integrable_on_domain _ (hDi i) phi
  have hIBP (i : Fin n) :
      (∫ x : Space n,Q x i*PDE.partialDeriv i (phi : Space n → ℝ) x)=
        -(∫ x : Space n,PDE.partialDeriv i (fun y => Q y i) x*phi x) := by
    have hweak := EllipticPdes.hasWeakFDerivOn_fderiv
      (μ := (volume : Measure (Space n))) (hQi i)
    simpa only [PDE.partialDeriv,smul_eq_mul,mul_comm] using!
      (hweak (EuclideanSpace.single i 1)).integral_eq
        phi.contDiff phi.hasCompactSupport phi.tsupport_subset
  have hZero : ∀ x : Space n,
      (∑ i : Fin n,PDE.partialDeriv i (fun y => Q y i) x*phi x)=0 := by
    intro x
    rw [← Finset.sum_mul]
    by_cases hx : x∈(Omega : Set (Space n))
    · change PDE.divergence Q x*phi x=0
      rw [hDiv x hx,zero_mul]
    · have hp : phi x=0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (phi.tsupport_subset h))
      rw [hp,mul_zero]
  calc
    (∫ x : Space n,⟪Q x,gradient (phi : Space n → ℝ) x⟫_ℝ)=
        ∫ x : Space n,∑ i : Fin n,Q x i*PDE.partialDeriv i (phi : Space n → ℝ) x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        change ⟪Q x,gradient (phi : Space n → ℝ) x⟫_ℝ =
          ∑ i : Fin n,Q x i*PDE.partialDeriv i (phi : Space n → ℝ) x
        rw [EuclideanSpace.real_inner_eq_sum]
        simp only [PDE.gradient_apply_eq_partialDeriv])
    _ = ∑ i : Fin n,∫ x : Space n,Q x i*PDE.partialDeriv i (phi : Space n → ℝ) x :=
      integral_finsetSum _ (fun i _ => hLeft i)
    _ = -(∑ i : Fin n,∫ x : Space n,
        PDE.partialDeriv i (fun y => Q y i) x*phi x) := by
      simp only [hIBP,Finset.sum_neg_distrib]
    _ = -(∫ x : Space n,∑ i : Fin n,
        PDE.partialDeriv i (fun y => Q y i) x*phi x) :=
      congrArg Neg.neg (integral_finsetSum _ (fun i _ => hRight i)).symm
    _ = 0 := by simp only [hZero,integral_zero,neg_zero]

end WeightedCalderon.Nonlinear
end
