module
public import SourceExteriorMoserRecurrence
public import FirstLogUniformExteriorMoserRecurrence
public import ExteriorMoserEssentialBound
public import GradientMoserExponent
public import RealMoserIteration

/-! True GLOBAL essential gradient estimate for actual original-weight capped
Dirichlet states, every real p>1. Source-only constants precede the actual
energy budget, both original caps and any chosen weak affine H1 state.
The PDE constructs every moment and genuine infinite Moser recurrence;
real summability and actual finite-Lp asymptotics give the literal native
gradient bound on the ENTIRE physical domain, not only compact interior
sets. No gradient band, recurrence, regularity or trace certificate is
supplied. Original-cap limit and closure continuity remain separate.
Reuse attributed accepted source/trace/Sobolev/Fatou, Analytic AI real
Moser and finite-moment proof; new global assembly Attributed adaptation with uniform domain-only first-log budget; Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 250000

 theorem exists_first_log_uniform_global_capped_gradient_bound {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (J1 : ℝ) (hJ1 : 0 ≤ J1) :
    ∃ C : ℝ,0 < C ∧ ∀ E0 : ℝ,0 ≤ E0 →
      ∀ b : Space (m+1) → ℝ,ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x ∈ D.carrier,‖gradient b x‖ ≤ J1) →
      ∀ ε : ℝ,0 < ε → ε ≤ 1 → ∀ L : ℝ,1 ≤ L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f0 →
      U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ≤ E0 →
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        ‖wkpGradientCLM U x‖ ≤ C*
          ((SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ+1+E0)^((2*cappedIterationBaseExponent p)⁻¹) := by
  obtain ⟨q,hq2,hq⟩ := exists_gradient_moser_sobolev_exponent (m+1) (by omega)
  have hqtop : q ≠ ⊤ := ne_of_lt (hq.trans_lt ENNReal.coe_lt_top)
  have hqReal : (2 : ℝ) < q.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hqtop hq2
  let χ := q.toReal/2
  have hχ : 1 < χ := by dsimp only [χ];linarith
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := ⟨by
    change volume.restrict (D.carrier : Set (Space (m+1))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt D.bounded.isCompact_closure.measure_lt_top⟩
  obtain ⟨K,Cm,Bm,hK,hCm,hBm,hSource⟩ :=
    exists_first_log_uniform_global_exterior_moser_recurrence D p hp f0 hf0 J1 hJ1 hq2 hq
  obtain ⟨M,hM,hRoots⟩ := exists_uniform_moser_root_bound Cm Bm χ hCm hBm hχ
  let A := ((m+1 : ℕ) : ℝ)*K^2
  let β := cappedIterationBaseExponent p
  let P := ((A+2)/2)^β*M
  let C := (2 : ℝ)^(1/2 : ℝ)*P^((2*β)⁻¹)
  have hA : 0 ≤ A := by dsimp only [A];positivity
  have hβ : 0 < β := cappedIterationBaseExponent_pos p hp
  have hP : 0 < P := by dsimp only [P];positivity
  have hC : 0 < C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro E0 hE0 b hb hbc hDb ε hε hε1 L hL U H hH htrace hweak henergy
  obtain ⟨W,hW,hMom,hE,hStep⟩ := hSource b hb hbc hDb ε hε hε1 L hL U H hH htrace hweak
  let E := exteriorMoserEnergy A p ε L χ U
  have hE0 : 0 < E 0 := zero_lt_one.trans_le (hE 0)
  have hroot := hRoots E hE hStep
  have hbudget (j) : (∫ x,exteriorNormalizedPowerSize (A+2) p ε L
      (gradientMoserPower p χ j) (wkpGradientCLM U x)
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ≤ E j := by
    change _ ≤ (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ+1+_
    have hvol : 0 ≤ (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ := ENNReal.toReal_nonneg
    linarith
  have hbound := ae_gradient_bound_of_exterior_moser_energies (A+2) p ε L χ (M*E 0)
    (by linarith) hp hε hε1 hL hχ (mul_pos hM hE0)
      (Lp.aestronglyMeasurable (wkpGradientCLM U)) E hE hroot hMom hbudget
  let I0 := (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ+1+E0
  have hI0 : 0 < I0 := by dsimp only [I0];have hh : 0 ≤ (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ := ENNReal.toReal_nonneg;linarith
  have hinit : E 0 ≤ I0 := by
    have hh := add_le_add (le_rfl : (SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))).real univ+1 ≤
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ+1) henergy
    simpa only [E,exteriorMoserEnergy,gradientMoserPower,pow_zero,sub_self,mul_zero,
      exteriorNormalizedPowerSize,zero_div,Real.rpow_zero,mul_one,nativeCappedRelativeSize,I0] using! hh
  have hpow := Real.rpow_le_rpow (mul_nonneg hP.le hE0.le)
    (mul_le_mul_of_nonneg_left hinit hP.le) (inv_nonneg.mpr (by positivity : 0 ≤ 2*β))
  have hfinal := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1/2 : ℝ))
  have heq : (2 : ℝ)^(1/2 : ℝ)*(P*I0)^((2*β)⁻¹)=C*I0^((2*β)⁻¹) := by
    rw [Real.mul_rpow hP.le hI0.le]
    dsimp only [C]
    ring
  filter_upwards [hbound] with x hx
  have hx' : ‖wkpGradientCLM U x‖ ≤ (2 : ℝ)^(1/2 : ℝ)*(P*E 0)^((2*β)⁻¹) := by
    convert! hx using 1 <;> dsimp only [P,β] <;> congr 1 <;> ring
  exact hx'.trans (hfinal.trans_eq heq)


end WeightedCalderon.Extension
