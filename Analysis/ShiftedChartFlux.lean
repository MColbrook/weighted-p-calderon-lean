module

public import PositionDependentPullback
public import PDE.Elliptic.Regularity.Quasilinear.Boundary.Chart.Extension

/-! True global chart extension for the nonlinear flux after subtracting data.
The datum's gradient is cut off only outside the chart core. Its actual
C1 compact support gives a true global Lipschitz constant. Actual derivative
Lipschitz control of J yields the required spatial variation proportional
to the new gradient norm. A positive linear repair outside the core gives
a genuinely global strongly monotone centered chart flux. These are actual
coefficient functions; no desired PDE regularity is a structure field.
Reuse: PDEAtlas Team Apache-2.0 chart geometry and cutoff flux estimates,
immutable commit 5667695a5658fd715b2b0066e961f33fe056b258. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set TopologicalSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def cutoffChartDatum (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :=
  σ.toFun y • g (E.symm y)

theorem cutoffChartDatum_contDiff
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hSymm : ContDiff ℝ 1 (fun y => E.symm y))
    (σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (cutoffChartDatum E σ g) :=
  (σ.contDiff.of_le (by simp)).smul (hg.comp hSymm)

theorem exists_lipschitz_cutoffChartDatum
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hSymm : ContDiff ℝ 1 (fun y => E.symm y))
    (σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : ContDiff ℝ 1 g) :
    ∃ B : ℝ≥0,LipschitzWith B (cutoffChartDatum E σ g) := by
  have hs : HasCompactSupport (cutoffChartDatum E σ g) := σ.hasCompactSupport.smul_right
  exact ContDiff.lipschitzWith_of_hasCompactSupport hs (cutoffChartDatum_contDiff E hSymm σ g hg) (by norm_num)

def extendedShiftedChartFlux
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (κ σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) (β : ℝ) :=
  cutoffFlux κ.toFun
    (positionPullbackFlux (fun y z => J (z+cutoffChartDatum E σ g y)-J (cutoffChartDatum E σ g y))
      (cutoffChartGradientMap E σ) (cutoffChartJacobian E σ)) β

theorem extendedShiftedChartFlux_zero
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (κ σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) (β : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : extendedShiftedChartFlux E J g κ σ β y 0=0 := by
  apply cutoffFlux_zero
  apply positionPullbackFlux_zero
  intro x
  simp only [zero_add,sub_self]

theorem extendedShiftedChartFlux_eq_on_core
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (κ σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) (β : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hκ : κ.toFun y=1) (hσ : σ.toFun y=1)
    (z : EuclideanSpace ℝ (Fin n)) :
    extendedShiftedChartFlux E J g κ σ β y z=
      chartFlux E (fun w => J (w+g (E.symm y))-J (g (E.symm y))) y z := by
  rw [extendedShiftedChartFlux,cutoffFlux_eq_of_eq_one _ _ _ hκ]
  obtain ⟨hT,hD⟩ := cutoffChartParameters_eq_of_eq_one E σ hσ
  simp only [positionPullbackFlux,hT,hD,cutoffChartDatum,hσ,one_smul,chartFlux]

theorem exists_extendedShiftedChartFlux_bounds
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hSymm : ContDiff ℝ 2 (fun y => E.symm y))
    (κ σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hκ : ∀ y,0≤κ.toFun y ∧ κ.toFun y≤1)
    (hκtarget : tsupport κ.toFun ⊆ E.target)
    (hσ : ∀ y ∈ tsupport κ.toFun,σ.toFun y=1)
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : Differentiable ℝ J) (hg : ContDiff ℝ 1 g)
    (C L : ℝ≥0) (hC : LipschitzWith C J) (hL : LipschitzWith L (fderiv ℝ J))
    (m : ℝ) (hm : 0 < m) (hmono : ∀ z w,m*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ) :
    ∃ β : ℝ,0 < β ∧ ∃ K D : ℝ≥0,
      (∀ y z w,β*‖z-w‖*‖z-w‖≤
        ⟪extendedShiftedChartFlux E J g κ σ β y z-extendedShiftedChartFlux E J g κ σ β y w,z-w⟫_ℝ) ∧
      ∀ x y z w,‖extendedShiftedChartFlux E J g κ σ β y w-extendedShiftedChartFlux E J g κ σ β x z‖≤
        (K : ℝ)*‖y-x‖*‖z‖+(D : ℝ)*‖w-z‖ := by
  obtain ⟨β0,hβ0,hcoer⟩ := exists_chartFlux_pairing_lower_bound_on_compact
    E (hE.of_le (by norm_num)) (hSymm.of_le (by norm_num))
      κ.hasCompactSupport hκtarget (fun z => z) (θ := 1) (by norm_num)
        (fun z w => by simp only [one_mul,real_inner_self_eq_norm_sq,pow_two]; exact le_rfl)
  let β := m*β0
  have hβ : 0 < β := mul_pos hm hβ0
  obtain ⟨M,D,hM,hD⟩ := exists_cutoffChartGradientMap_bounds E hE hSymm σ
  obtain ⟨B,H,hB,hH⟩ := exists_cutoffChartJacobian_bounds E hSymm σ
  obtain ⟨G,hG⟩ := exists_lipschitz_cutoffChartDatum E (hSymm.of_le (by norm_num)) σ g hg
  obtain ⟨R,hR⟩ := ContDiff.lipschitzWith_of_hasCompactSupport κ.hasCompactSupport
    (show ContDiff ℝ 1 κ.toFun from κ.contDiff.of_le (by simp)) (by norm_num)
  let A (y z : EuclideanSpace ℝ (Fin n)) := J (z+cutoffChartDatum E σ g y)-J (cutoffChartDatum E σ g y)
  have hAzero (y : EuclideanSpace ℝ (Fin n)) : A y 0=0 := by simp only [A,zero_add,sub_self]
  have hALip (y : EuclideanSpace ℝ (Fin n)) : LipschitzWith C (A y) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [A,dist_eq_norm,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using
      hC.norm_sub_le (z+cutoffChartDatum E σ g y) (w+cutoffChartDatum E σ g y)
  have hAspace (x y z : EuclideanSpace ℝ (Fin n)) : ‖A y z-A x z‖≤((L*G : ℝ≥0) : ℝ)*‖y-x‖*‖z‖ := by
    have h := shiftedWeightedFlux_parameter_bound J hJ C L hC hL (fun _ => 1)
      (cutoffChartDatum E σ g) 1 0 G (fun _ => by norm_num) (by intro x y; simp) hG x y z
    simpa only [A,shiftedWeightedFlux,one_smul,zero_mul,zero_add,one_mul] using h
  let F := positionPullbackFlux A (cutoffChartGradientMap E σ) (cutoffChartJacobian E σ)
  let K0 : ℝ≥0 := H*C*M^2+2*B*C*M*D+B*M^2*(L*G)
  let C0 : ℝ≥0 := B*M^2*C
  let b0 : ℝ≥0 := ⟨β,hβ.le⟩
  have hstate (x z w : EuclideanSpace ℝ (Fin n)) : ‖F x z-F x w‖≤(C0 : ℝ)*‖z-w‖ := by
    have h := norm_positionPullbackFlux_joint_sub_le A C (L*G) hALip hAzero hAspace
      (cutoffChartGradientMap E σ) (cutoffChartJacobian E σ) M B D H
        (hM x) (hM x) (hB x) (hB x) (hD x x) (hH x x) w z
    simpa only [F,C0,sub_self,norm_zero,mul_zero,zero_mul,zero_add] using h
  have hspace (x y z : EuclideanSpace ℝ (Fin n)) : ‖F y z-F x z‖≤(K0 : ℝ)*‖y-x‖*‖z‖ :=
    norm_positionPullbackFlux_spatial_sub_le A C (L*G) hALip hAzero hAspace
      (cutoffChartGradientMap E σ) (cutoffChartJacobian E σ) M B D H
        (hM x) (hM y) (hB x) (hD y x) (hH y x) z
  have hcoerF (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ tsupport κ.toFun)
      (z w : EuclideanSpace ℝ (Fin n)) : β*‖z-w‖*‖z-w‖≤⟪F y z-F y w,z-w⟫_ℝ := by
    obtain ⟨hT,hJac⟩ := cutoffChartParameters_eq_of_eq_one E σ (hσ y hy)
    have heq (v : EuclideanSpace ℝ (Fin n)) : F y v=chartFlux E (A y) y v := by
      dsimp only [F,positionPullbackFlux,chartFlux]
      rw [hT,hJac]
    rw [heq z,heq w]
    have hbase := hcoer y hy z w
    simp only [chartFlux,pullbackFlux_pairing_sub,real_inner_self_eq_norm_sq] at hbase ⊢
    have hmon := hmono (chartGradientMap E y z+cutoffChartDatum E σ g y)
      (chartGradientMap E y w+cutoffChartDatum E σ g y)
    simp only [add_sub_add_right_eq_sub] at hmon
    have hpair : A y (chartGradientMap E y z)-A y (chartGradientMap E y w)=
        J (chartGradientMap E y z+cutoffChartDatum E σ g y)-
          J (chartGradientMap E y w+cutoffChartDatum E σ g y) := by dsimp only [A];abel
    rw [hpair]
    calc
      β*‖z-w‖*‖z-w‖=m*(β0*‖z-w‖*‖z-w‖) := by dsimp only [β];ring
      _≤ m*(inverseChartJacobianWeight E y*‖chartGradientMap E y z-chartGradientMap E y w‖^2) :=
        mul_le_mul_of_nonneg_left hbase hm.le
      _=inverseChartJacobianWeight E y*(m*‖chartGradientMap E y z-chartGradientMap E y w‖^2) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hmon (inverseChartJacobianWeight_nonneg E y)
  refine ⟨β,hβ,K0+R*(C0+b0),C0+b0,?_,?_⟩
  · intro y z w
    apply cutoffFlux_pairing_lower_bound κ.toFun F (hκ y).1 (hκ y).2 le_rfl
    intro hy v u
    exact hcoerF y (subset_tsupport κ.toFun hy) v u
  · intro x y z w
    have hs := norm_cutoffFlux_state_sub_le κ.toFun F β (hκ y).1 (hκ y).2 C0.coe_nonneg (hstate y) z w
    have hx0 : F x 0=0 := positionPullbackFlux_zero A hAzero _ _ x
    have hκabs : |κ.toFun y|≤1 := by rw [abs_of_nonneg (hκ y).1];exact (hκ y).2
    have hκdiff : |κ.toFun y-κ.toFun x|≤(R : ℝ)*‖y-x‖ := by
      simpa only [Real.norm_eq_abs,_root_.TestFunction.toFun_eq_coe] using hR.norm_sub_le y x
    have ht := norm_cutoffFlux_spatial_sub_le κ.toFun F β hκabs hκdiff R.coe_nonneg hx0 (hstate x) (hspace x y) z
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (cutoffFlux κ.toFun F β y w) (cutoffFlux κ.toFun F β y z) (cutoffFlux κ.toFun F β x z)
    simp only [abs_of_pos hβ] at hs ht
    change ‖cutoffFlux κ.toFun F β y w-cutoffFlux κ.toFun F β x z‖≤
      ((K0 : ℝ)+R*((C0 : ℝ)+β))*‖y-x‖*‖z‖+((C0 : ℝ)+β)*‖w-z‖
    exact htriangle.trans ((add_le_add hs ht).trans_eq (add_comm _ _))


end WeightedCalderon.Extension
