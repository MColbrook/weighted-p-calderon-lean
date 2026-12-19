module
public import NewtonianQuadraticDefectSupport
public import NativePointSupportShrinkingZero
public import QuadraticCoefficientCutoffBudget
public import NativeCompactActionMass
public import PoleCutoffNativeSequence
import Mathlib.Tactic

/-! A quadratically vanishing smooth coefficient perturbation creates NO point
mass in the Newtonian defect. Genuine local adjointness gives point support;
actual shrinking tests, cancelled operator jets and true r^2 masses force zero.
No point law or point-supported/order certificate is assumed.
Codex AI; attributed cutoff, mass and native tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace PotentialTheory
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem newtonianMatrixDefect_eq_zero_of_quadratic_coefficients
    (hn : 3≤n) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x=a j i x)
    (R B : ℝ) (hR : 0<R) (hB : 0≤B)
    (hVal : ∀ x∈ball (0 : E) R,∀ i j,|a i j x|≤B*‖x‖^2)
    (hDer : ∀ x∈ball (0 : E) R,∀ k i j,|PDE.partialDeriv k (a i j) x|≤B*‖x‖) :
    newtonianMatrixDefect (by omega) ⟨ball (0 : E) R,isOpen_ball⟩ a ha=0 := by
  let Ω : Opens E := ⟨ball (0 : E) R,isOpen_ball⟩
  let L := nativeLocalMatrixOperatorCLM (show 0<n by omega) Ω a
    (fun i j => (ha i j).contDiffOn)
  let P : 𝓓'(Ω,ℝ) := Distribution.ofFun Ω (fundamentalSolution n)
    (volume.restrict (Ω : Set E)) ⊤
  let Q : 𝓓'(Ω,ℝ) := Distribution.ofFun Ω (newtonianCoefficientResidual a)
    (volume.restrict (Ω : Set E)) ⊤
  let D : 𝓓'(Ω,ℝ) := newtonianMatrixDefect (by omega) Ω a ha
  have hPhi : LocallyIntegrableOn (fundamentalSolution n) (Ω : Set E) :=
    (locallyIntegrable_fundamentalSolution n).locallyIntegrableOn _
  obtain ⟨hRes,M,hM,hResMass⟩ := newtonian_residual_integrable_and_quadratic_mass
    hn a ha R B hR hB hVal hDer
  have hDsupport := newtonianMatrixDefect_point_supported (show 0<n by omega)
    Ω a ha hs hRes
  obtain ⟨I,hI,hPhiMass⟩ := exists_newtonian_absolute_mass_ball hn
  let R0 : ℝ := min (R/4) 1
  have hR0 : 0<R0 := lt_min (by positivity) (by norm_num)
  have hR0R : R0≤R/4 := min_le_left _ _
  have hR01 : R0≤1 := min_le_right _ _
  have hBall : closedBall (0 : E) R0⊆(Ω : Set E) := by
    exact closedBall_subset_ball (by dsimp only [R0] at hR0R ⊢; linarith)
  obtain ⟨beta,hbeta,hbc,hbs,hb1,C,hC,hCb⟩ :=
    exists_unit_cutoff_with_uniform_jets (n := n)
  obtain ⟨r,chi,hrlim,hr,hchi,hchi1,hchis⟩ :=
    exists_native_poleCutoff_sequence Ω 0 R0 hR0 hBall beta hbeta hbs hb1
  have hBound : ∀ phi : 𝓓(Ω,ℝ),∃ A : ℝ,∀ k : ℕ,
      ‖D (localNativeTestProduct Ω (chi k) (chi k).contDiff.contDiffOn phi)‖≤A*(r k)^2 := by
    intro phi
    obtain ⟨Bp,hBp,hpjets⟩ := phi.hasCompactSupport.exists_bound_iteratedFDeriv phi.contDiff 2
    let K : ℝ := 4*Bp*C
    have hK : 0≤K := by dsimp only [K]; positivity
    let J : ℝ := 2*(n : ℝ)^2*B*K
    have hJ : 0≤J := by dsimp only [J]; positivity
    refine ⟨J*(4*I)+K*M,fun k => ?_⟩
    let psi : 𝓓(Ω,ℝ) :=
      localNativeTestProduct Ω (chi k) (chi k).contDiff.contDiffOn phi
    have hpsi : (psi : E → ℝ)=fun y => phi y*poleCutoff beta 0 (r k) y := by
      funext y
      change phi y*chi k y=_
      rw [congrFun (hchi k) y]
    have hps : tsupport (psi : E → ℝ)⊆closedBall (0 : E) (r k) := by
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      by_contra hnot
      have hz : chi k x=0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hnot (hchis k h))
      apply hx
      change phi x*chi k x=0
      rw [hz,mul_zero]
    have hsmall : closedBall (0 : E) (r k)⊆(Ω : Set E) :=
      (closedBall_subset_closedBall (hr k).2).trans hBall
    have hr1 : r k≤1 := (hr k).2.trans hR01
    have hJets (j : ℕ) (hj : j≤2) (x : E) :
        ‖iteratedFDeriv ℝ j (psi : E → ℝ) x‖≤K*((r k)⁻¹)^j := by
      rw [hpsi]
      exact poleCutoff_uniform_product_jets beta hbeta C hC hCb phi phi.contDiff
        Bp hBp hpjets 0 (r k) (hr k).1 hr1 j hj x
    have hLP (x : E) (hx : x∈closedBall (0 : E) (r k)) : |L psi x|≤J := by
      have hxΩ : x∈ball (0 : E) R := hsmall hx
      have hxnorm : ‖x‖≤r k := mem_closedBall_zero_iff.mp hx
      have hValSmall (i j : Fin n) : |a i j x|≤B*(r k)^2 :=
        (hVal x hxΩ i j).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxnorm 2) hB)
      have hDerSmall (i j : Fin n) : |PDE.partialDeriv i (a i j) x|≤B*r k :=
        (hDer x hxΩ i i j).trans (mul_le_mul_of_nonneg_left hxnorm hB)
      have hEstimate := scalarMatrixNegativeDivergence_quadratic_jet_bound
        a psi psi.contDiff x
        (fun i j => ((ha i j).differentiable (by simp)).differentiableAt)
        B K (r k) hB hK (hr k).1 hValSmall hDerSmall (fun j hj => hJets j hj x)
      have he : L psi x=scalarMatrixNegativeDivergence a psi x := by
        change nativeLocalMatrixOperatorCLM (show 0<n by omega) Ω a
          (fun i j => (ha i j).contDiffOn) psi x=_
        rw [nativeLocalMatrixOperatorCLM_apply]
        exact (scalarMatrixNegativeDivergence_eq_negative_row_divergence
          a ha psi psi.contDiff x).symm
      rw [he]
      exact hEstimate
    have hLPs : tsupport (L psi : E → ℝ)⊆closedBall (0 : E) (r k) :=
      (native_global_matrix_test_tsupport (show 0<n by omega) Ω a ha psi).trans hps
    have hPBound : ‖P (L psi)‖≤J*(4*I)*(r k)^2 := by
      have hact := native_ofFun_action_compact_mass_bound Ω (fundamentalSolution n) hPhi
        (L psi) (closedBall (0 : E) (r k)) (isCompact_closedBall _ _)
        hsmall hLPs J hJ hLP
      have hphiInt := (hPhiMass (2*r k) (by linarith [(hr k).1])).1
      have hMass : (∫ x in closedBall (0 : E) (r k),|fundamentalSolution n x|)≤
          (4*I)*(r k)^2 := by
        calc
          _ ≤∫ x in ball (0 : E) (2*r k),|fundamentalSolution n x| :=
            setIntegral_mono_set hphiInt (ae_of_all _ (fun x => abs_nonneg _))
              (ae_of_all _ fun x hx => closedBall_subset_ball (by linarith [(hr k).1]) hx)
          _ =(2*r k)^2*I := (hPhiMass (2*r k) (by linarith [(hr k).1])).2
          _ =(4*I)*(r k)^2 := by ring
      exact hact.trans ((mul_le_mul_of_nonneg_left hMass hJ).trans_eq (by ring))
    have hQBound : ‖Q psi‖≤K*M*(r k)^2 := by
      have hValPsi (x : E) (hx : x∈closedBall (0 : E) (r k)) : |psi x|≤K := by
        simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
          using hJets 0 (by omega) x
      have hact := native_ofFun_action_compact_mass_bound Ω (newtonianCoefficientResidual a) hRes
        psi (closedBall (0 : E) (r k)) (isCompact_closedBall _ _)
        hsmall hps K hK hValPsi
      have hTwo : 2*r k≤R := by linarith [(hr k).2,hR0R]
      exact hact.trans ((mul_le_mul_of_nonneg_left
        (hResMass (r k) (hr k).1 hTwo) hK).trans_eq (by ring))
    change ‖P (L psi)-Q psi‖≤_
    calc
      _ ≤‖P (L psi)‖+‖Q psi‖ := norm_sub_le _ _
      _ ≤J*(4*I)*(r k)^2+K*M*(r k)^2 := add_le_add hPBound hQBound
      _ =(J*(4*I)+K*M)*(r k)^2 := by ring
  have hz := native_point_supported_zero_of_shrinking_test_bound Ω 0 D hDsupport
    chi hchi1 (fun k => (r k)^2)
    (by simpa only [zero_pow (by norm_num : (2 : ℕ)≠0)] using hrlim.pow 2) hBound
  exact hz

end WeightedCalderon.DistributionRegularity
