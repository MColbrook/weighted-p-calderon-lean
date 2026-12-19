module
public import NewtonianKernelProductMeasurability
public import NewtonianKernelPotential
public import NewtonianDominatedColumns
import Mathlib.Tactic

/-! Actual uniform L1 mass and every off-pole value bound for SAME-G rough
Newtonian corrections. Joint measurability/majorants and EVERY fixed-row
measurability are derived from true off-diagonal continuity and actual load
measurability. No pole L2, row-continuity or Fubini certificate.
Codex AI; separately reviewed ordinary potential/mass tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+3))

theorem exists_uniform_newtonian_kernel_potential_mass_and_values
    (S : Set E) (R : ℝ) (hR : 0≤R) (hBS : closedBall (0 : E) R⊆S)
    (G : E×E → ℝ) (hG : ContinuousOn G (OffDiagonal S))
    (Cg Cf : ℝ) (hCg : 0≤Cg) (hCf : 0≤Cf)
    (hGPow : ∀ x∈closedBall (0 : E) R,∀ z∈closedBall (0 : E) R,x≠z →
      |G (x,z)|≤Cg/dist x z^(m+1)) :
    ∃ C J : ℝ,0≤C ∧ 0≤J ∧
      ∀ q∈closedBall (0 : E) R,∀ F : E → ℝ,
        AEStronglyMeasurable F (volume.restrict (closedBall (0 : E) R)) →
        (∀ z∈closedBall (0 : E) R,z≠q → |F z|≤Cf/dist z q^(m+1)) →
        IntegrableOn (fun x => ∫ z in closedBall (0 : E) R,G (x,z)*F z)
          (closedBall (0 : E) R) ∧
        (∫ x in closedBall (0 : E) R,‖∫ z in closedBall (0 : E) R,G (x,z)*F z‖)≤J ∧
        ∀ x∈closedBall (0 : E) R,x≠q →
          IntegrableOn (fun z => G (x,z)*F z) (closedBall (0 : E) R) ∧
          ‖∫ z in closedBall (0 : E) R,G (x,z)*F z‖≤
            (Cg*Cf*C)/dist x q^m ∧
          dist x q^(m+1)*‖∫ z in closedBall (0 : E) R,G (x,z)*F z‖≤
            (Cg*Cf*C)*dist x q := by
  obtain ⟨C,hC,hPoint⟩ := exists_subleading_dominated_kernel_potential_bound (m := m) R hR
  obtain ⟨I,hI,hMass⟩ := exists_uniform_inverse_distance_closedBall_mass
    (n := m+3) (by omega) m (by omega) R hR
  let M : ℝ := Cg*Cf
  have hM : 0≤M := mul_nonneg hCg hCf
  let J : ℝ := (M*C)*I
  have hJ : 0≤J := by dsimp only [J]; positivity
  refine ⟨C,J,hC,hJ,?_⟩
  intro q hq F hF hFPow
  let B : Set E := closedBall 0 R
  let μ : Measure E := volume.restrict B
  let V : E → ℝ := fun x => ∫ z in B,G (x,z)*F z
  obtain ⟨hMeas,hBound⟩ := offDiagonal_power_kernel_load_product
    S B measurableSet_closedBall hBS G hG q F hF (m+1) Cg Cf hCg hCf hGPow hFPow
  have hJoint := (newtonian_dominated_integral_integral_swap
    (n := m+3) (by omega) (m+1) (by omega) R hR q hq
    (fun p => G p*F p.2) M hM hMeas hBound).1
  have hVI : IntegrableOn V B := hJoint.integral_prod_left
  have hEvery (x : E) (hx : x∈B) (hxq : x≠q) :
      IntegrableOn (fun z => G (x,z)*F z) B ∧
      ‖V x‖≤(M*C)/dist x q^m ∧
      dist x q^(m+1)*‖V x‖≤(M*C)*dist x q := by
    have hGrow : ContinuousOn (fun z : E => G (x,z)) (B\{x}) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn (by
        intro z hz
        exact ⟨hBS hx,hBS hz.1,fun h => hz.2 (mem_singleton_iff.mpr h.symm)⟩)
    have hGMeas := punctured_continuous_aestronglyMeasurable
      B measurableSet_closedBall x (fun z : E => G (x,z)) hGrow
    have hRowMeas : AEStronglyMeasurable (fun z => G (x,z)*F z) μ := hGMeas.mul hF
    have hRowBound : ∀ᵐ z ∂μ,
        ‖G (x,z)*F z‖≤M*(((dist z x)^(m+1))⁻¹*((dist z q)^(m+1))⁻¹) := by
      filter_upwards [self_mem_ae_restrict measurableSet_closedBall,
        ae_restrict_of_ae (volume.ae_ne x),ae_restrict_of_ae (volume.ae_ne q)]
        with z hz hzx hzq
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      calc
        _ ≤(Cg/dist x z^(m+1))*(Cf/dist z q^(m+1)) :=
          mul_le_mul (hGPow x hx z hz (Ne.symm hzx)) (hFPow z hz hzq)
            (abs_nonneg _) (div_nonneg hCg (pow_nonneg dist_nonneg _))
        _ =M*(((dist z x)^(m+1))⁻¹*((dist z q)^(m+1))⁻¹) := by
          simp only [dist_comm z x,div_eq_mul_inv,M]
          ring
    exact hPoint M hM x hx q hq hxq (fun z => G (x,z)*F z) hRowMeas hRowBound
  have hMajInt : IntegrableOn (fun x : E => (M*C)*((dist x q)^m)⁻¹) B :=
    ((hMass q hq).1).const_mul (M*C)
  have hValueAE : ∀ᵐ x ∂μ,‖V x‖≤(M*C)*((dist x q)^m)⁻¹ := by
    filter_upwards [self_mem_ae_restrict measurableSet_closedBall,
      ae_restrict_of_ae (volume.ae_ne q)] with x hx hxq
    simpa only [div_eq_mul_inv] using (hEvery x hx hxq).2.1
  have hVMass : (∫ x in B,‖V x‖)≤J := by
    calc
      _ ≤∫ x in B,(M*C)*((dist x q)^m)⁻¹ :=
        integral_mono_ae hVI.norm hMajInt hValueAE
      _ =(M*C)*(∫ x in B,((dist x q)^m)⁻¹) := integral_const_mul _ _
      _ ≤(M*C)*I := mul_le_mul_of_nonneg_left (hMass q hq).2 (mul_nonneg hM hC)
      _ =J := rfl
  exact ⟨hVI,hVMass,fun x hx hxq => hEvery x hx hxq⟩

end WeightedCalderon.DistributionRegularity
