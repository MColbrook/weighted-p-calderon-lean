module
public import NewtonianKernelProductMeasurability
public import NewtonianKernelPotential
public import NativeScalarMatrixAction
import Mathlib.Tactic

/-! Genuine SAME-kernel rough correction matrix source law.
Actual off-diagonal continuity and inverse-power bounds derive product
measurability/integrability; compact-test support and true column laws
then give the exact native distribution action by ordinary Fubini.
No rough-source L2, V continuity or correction/source certificate is assumed.
Codex AI; attributed and separately reviewed native tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem power_dominated_measurable_load_integrableOn_closedBall
    (hn : 1≤n) (k : ℕ) (hk : k<n) (R : ℝ) (hR : 0≤R)
    (q : E) (hq : q∈closedBall (0 : E) R) (F : E → ℝ)
    (hF : AEStronglyMeasurable F (volume.restrict (closedBall (0 : E) R)))
    (Cf : ℝ) (hCf : 0≤Cf)
    (hPow : ∀ z∈closedBall (0 : E) R,z≠q → |F z|≤Cf/dist z q^k) :
    IntegrableOn F (closedBall (0 : E) R) := by
  obtain ⟨I,hI,hMass⟩ := exists_uniform_inverse_distance_closedBall_mass hn k hk R hR
  have hMajor := ((hMass q hq).1).const_mul Cf
  apply hMajor.mono' hF
  filter_upwards [self_mem_ae_restrict measurableSet_closedBall,
    ae_restrict_of_ae (volume.ae_ne q)] with z hz hzq
  simpa only [Real.norm_eq_abs,div_eq_mul_inv] using hPow z hz hzq

theorem newtonian_kernel_matrix_correction_native_source
    (hn : 1≤n) (S : Set E) (R : ℝ) (hR : 0≤R)
    (hBS : closedBall (0 : E) R⊆S)
    (G : E×E → ℝ) (hG : ContinuousOn G (OffDiagonal S))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (k : ℕ) (hk : k<n) (Cg Cf : ℝ) (hCg : 0≤Cg) (hCf : 0≤Cf)
    (hGPow : ∀ x∈closedBall (0 : E) R,∀ z∈closedBall (0 : E) R,x≠z →
      |G (x,z)|≤Cg/dist x z^k)
    (hColumns : ∀ z∈closedBall (0 : E) R,
      ∀ phi : 𝓓(⟨ball (0 : E) R,isOpen_ball⟩,ℝ),
        (∫ x,G (x,z)*scalarMatrixNegativeDivergence a phi x)=phi z)
    (q : E) (hq : q∈closedBall (0 : E) R) (F : E → ℝ)
    (hF : AEStronglyMeasurable F (volume.restrict (closedBall (0 : E) R)))
    (hFPow : ∀ z∈closedBall (0 : E) R,z≠q → |F z|≤Cf/dist z q^k) :
    let Ω : Opens E := ⟨ball (0 : E) R,isOpen_ball⟩
    let V : E → ℝ := fun x => ∫ z in closedBall (0 : E) R,G (x,z)*F z
    LocallyIntegrableOn F (Ω : Set E) ∧
    IntegrableOn V (closedBall (0 : E) R) ∧
    LocallyIntegrableOn V (Ω : Set E) ∧
    ∀ phi : 𝓓(Ω,ℝ),
      Distribution.ofFun Ω V (volume.restrict (Ω : Set E)) ⊤
        (matrixTestOperator a ha Ω phi)=
      Distribution.ofFun Ω F (volume.restrict (Ω : Set E)) ⊤ phi := by
  let B : Set E := closedBall 0 R
  let Ω : Opens E := ⟨ball (0 : E) R,isOpen_ball⟩
  let V : E → ℝ := fun x => ∫ z in B,G (x,z)*F z
  have hFI := power_dominated_measurable_load_integrableOn_closedBall
    hn k hk R hR q hq F hF Cf hCf hFPow
  have hFL : LocallyIntegrableOn F (Ω : Set E) :=
    (hFI.mono_set ball_subset_closedBall).locallyIntegrableOn
  obtain ⟨hMeas,hBound⟩ := offDiagonal_power_kernel_load_product
    S B measurableSet_closedBall hBS G hG q F hF k Cg Cf hCg hCf hGPow hFPow
  have hJoint := (newtonian_dominated_integral_integral_swap hn k hk R hR q hq
    (fun p => G p*F p.2) (Cg*Cf) (mul_nonneg hCg hCf) hMeas hBound).1
  have hVI : IntegrableOn V B := hJoint.integral_prod_left
  have hVL : LocallyIntegrableOn V (Ω : Set E) :=
    (hVI.mono_set ball_subset_closedBall).locallyIntegrableOn
  refine ⟨hFL,hVI,hVL,?_⟩
  intro phi
  let t : E → ℝ := scalarMatrixNegativeDivergence a phi
  have ht : ContDiff ℝ ∞ t := contDiff_scalarMatrixNegativeDivergence a ha phi phi.contDiff
  have htc : HasCompactSupport t := hasCompactSupport_scalarMatrixNegativeDivergence
    a phi phi.hasCompactSupport
  obtain ⟨M,hM,hJets⟩ := htc.exists_bound_iteratedFDeriv ht 0
  have htM (x : E) : ‖t x‖≤M := by
    simpa only [norm_iteratedFDeriv_zero] using hJets 0 (Nat.le_refl 0) x
  have htZero (x : E) (hx : x∉B) : t x=0 :=
    scalarMatrixNegativeDivergence_zero_off_tsupport a phi x
      (fun h => hx (ball_subset_closedBall (phi.tsupport_subset h)))
  have hSource : ∀ᵐ z ∂volume.restrict B,(∫ x in B,G (x,z)*t x)=phi z := by
    filter_upwards [self_mem_ae_restrict measurableSet_closedBall] with z hz
    have he : (∫ x in B,G (x,z)*t x)=∫ x,G (x,z)*t x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [htZero x hx,mul_zero])
    exact he.trans (hColumns z hz phi)
  have hPair := (newtonian_dominated_kernel_source_identity
    hn k hk R hR q hq G F t phi (Cg*Cf) M (mul_nonneg hCg hCf) hM
    hMeas hBound ht.continuous.stronglyMeasurable htM hSource).2
  have hSetL : (∫ x in B,V x*t x)=∫ x,V x*t x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [htZero x hx,mul_zero])
  have hSetR : (∫ x in B,F x*phi x)=∫ x,F x*phi x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by
        have hz : phi x=0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (ball_subset_closedBall (phi.tsupport_subset h)))
        rw [hz,mul_zero])
  have hActV := ofFun_scalar_matrix_test_action Ω a ha V hVL phi
  have hActF := native_ofFun_action_eq_global_integral Ω F hFL phi
  exact hActV.trans (hSetL.symm.trans (hPair.trans (hSetR.trans hActF.symm)))

end WeightedCalderon.DistributionRegularity
