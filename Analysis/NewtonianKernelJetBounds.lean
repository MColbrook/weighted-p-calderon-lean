module
public import NewtonianAbsoluteMass
public import NativeShiftedGreenJets
public import SmoothCompactFunctionGerm
import Mathlib.Tactic

/-! Actual all-order Newtonian kernel jet bounds. Compact unit-sphere bounds,
true homogeneity, a constructed global smooth germ and genuine affine-jet
identification give C_j/norm(x)^(n-2+j). No derivative cap is supplied.
New AI proof Codex AI; PDEAtlas/Mathlib and attributed affine
source tools reused. The singular total representative is not smooth at zero. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric PotentialTheory
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_newtonian_kernel_jet_bound
    (hn : 3≤n) (j : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ x : E,x≠0 →
      ‖iteratedFDeriv ℝ j (fundamentalSolution n) x‖≤C/‖x‖^((n-2)+j) := by
  have hCont : ContinuousOn (iteratedFDeriv ℝ j (fundamentalSolution n))
      (sphere (0 : E) 1) := by
    intro u hu
    have hnorm : ‖u‖=1 := mem_sphere_zero_iff_norm.mp hu
    have hne : u≠0 := by intro h; rw [h,norm_zero] at hnorm; norm_num at hnorm
    exact ((contDiffAt_fundamentalSolution n u hne).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨A,hA⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hCont
  let C : ℝ := max A 0
  have hC : 0≤C := le_max_right _ _
  refine ⟨C,hC,fun x hx => ?_⟩
  let r : ℝ := ‖x‖
  have hr : 0<r := norm_pos_iff.mpr hx
  let u : E := r⁻¹ • x
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hru : r • u=x := smul_inv_smul₀ hr.ne' x
  have hu0 : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have hunit : ‖iteratedFDeriv ℝ j (fundamentalSolution n) u‖≤C :=
    (hA u (mem_sphere_zero_iff_norm.mpr hu)).trans (le_max_left _ _)
  let c : ℝ := (r^(n-2))⁻¹
  have hc : 0≤c := inv_nonneg.mpr (pow_nonneg hr.le _)
  by_cases hj : j=0
  · subst j
    have he : fundamentalSolution n x=c*fundamentalSolution n u := by
      rw [← hru]
      exact newtonian_fundamentalSolution_positive_smul hn r hr u
    rw [norm_iteratedFDeriv_zero,he,Real.norm_eq_abs,abs_mul,abs_of_nonneg hc]
    have hunit0 : |fundamentalSolution n u|≤C := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hunit
    exact (mul_le_mul_of_nonneg_left hunit0 hc).trans_eq (by
      simp only [Nat.add_zero]
      change (r^(n-2))⁻¹*C=C/r^(n-2)
      rw [div_eq_mul_inv,mul_comm])
  · let U : Set E := ({(0 : E)} : Set E)ᶜ
    have hU : IsOpen U := isClosed_singleton.isOpen_compl
    have hΦ : ContDiffOn ℝ ∞ (fundamentalSolution n) U := by
      intro z hz
      exact (contDiffAt_fundamentalSolution n z (by simpa only
        [U,mem_compl_iff,mem_singleton_iff] using hz)).contDiffWithinAt
    have huU : ({u} : Set E)⊆U := by
      intro z hz
      have he : z=u := mem_singleton_iff.mp hz
      subst z
      simpa only [U,mem_compl_iff,mem_singleton_iff] using hu0
    obtain ⟨psi,hpsi⟩ := exists_global_compact_smooth_function_germ
      U {u} hU isCompact_singleton huU (fundamentalSolution n) hΦ
    have hpu := hpsi u (mem_singleton u)
    have hComp : ContDiff ℝ ∞ (fun z : E => psi (z+u)) :=
      psi.contDiff.comp (contDiff_id.add contDiff_const)
    let H : E → ℝ := fun z => c*psi (z+u)
    have hH : ContDiff ℝ ∞ H := hComp.const_smul c
    have ht : Tendsto (fun z : E => z+u) (nhds 0) (nhds u) := by
      have hct : Continuous (fun z : E => z+u) := by fun_prop
      simpa only [zero_add] using hct.tendsto 0
    have hgerm : H=ᶠ[nhds (0 : E)] fun z => fundamentalSolution n (x+r • z)+0 := by
      filter_upwards [hpu.comp_tendsto ht] with z hz
      change c*psi (z+u)=_
      change psi (z+u)=fundamentalSolution n (z+u) at hz
      rw [hz,add_zero]
      have hs : x+r • z=r • (z+u) := by rw [smul_add,hru];abel
      rw [hs,newtonian_fundamentalSolution_positive_smul hn r hr]
    have hDpsi := (hpu.iteratedFDeriv ℝ j).eq_of_nhds
    have hDH : iteratedFDeriv ℝ j H 0 =
        c • iteratedFDeriv ℝ j (fundamentalSolution n) u := by
      change iteratedFDeriv ℝ j (c • (fun z : E => psi (z+u))) 0=_
      rw [iteratedFDeriv_const_smul_apply
        ((hComp.of_le (by simp) : ContDiff ℝ j (fun z : E => psi (z+u))).contDiffAt),
        iteratedFDeriv_comp_add_right j u 0,zero_add,hDpsi]
    have hd := native_iteratedFDeriv_of_shifted_affine_germ
      (fundamentalSolution n) H hH x r hr 0 hgerm j hj
    rw [hDH] at hd
    have hnorm : ‖iteratedFDeriv ℝ j (fundamentalSolution n) x‖ =
        (r^((n-2)+j))⁻¹*‖iteratedFDeriv ℝ j (fundamentalSolution n) u‖ := by
      rw [hd,norm_smul,norm_smul]
      simp only [Real.norm_eq_abs,abs_pow,abs_inv,abs_of_pos hr,abs_of_nonneg hc]
      dsimp only [c]
      rw [pow_add,mul_inv]
      simp only [inv_pow]
      ring
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left hunit
      (inv_nonneg.mpr (pow_nonneg hr.le _))).trans_eq (by
        change (r^((n-2)+j))⁻¹*C=C/r^((n-2)+j)
        rw [div_eq_mul_inv,mul_comm])

end WeightedCalderon.DistributionRegularity
