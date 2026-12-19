module
public import NativeCubeTailBound
public import NativeTraceIdeal
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Flux

/-! Actual nonlinear gradient tests admitted by genuine signed-component tails.
For a real H2 state the pinned weak chain rule constructs genuine H1
components of a C1 globally Lipschitz flux. If the flux vanishes on a cube,
its absolute values are dominated by a genuine finite sum of the actual
signed component H10 tails. The proved native trace order ideal supplies
H10 membership, retaining every actual weak derivative formula. The source
must still construct those true signed component tails; no PDE/global
range/continuity or regularization-uniform bound is asserted here.
Reuse PDEAtlas Team Apache-2.0 actual H2 flux weak chain rule and native
trace lattice/kernel; new assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary SobolevSpace.Approximation.UpToBoundary
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem exists_native_H10_cube_vanishing_gradient_tests {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} [hΩ : C1ExtensionAtlas (m+1) Ω]
    (P : InwardPartition Ω) (hΩb : Bornology.IsBounded Ω)
    (W : WkpSpaceOn (m+1) 2 2 Ω) (K : ℝ) (hK : 0 ≤ K) (C : ℝ≥0)
    (J : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith C J)
    (hzero : ∀ q : EuclideanSpace ℝ (Fin (m+1)),(∀ i,|q i| ≤ K) → J q=0)
    (Tplus Tminus : Fin (m+1) → H10SpaceOn (m+1) Ω)
    (hplus : ∀ᵐ x ∂domainMeasure (m+1) Ω,∀ i,
      baseRepresentative (Tplus i).val x=
        max (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0)
    (hminus : ∀ᵐ x ∂domainMeasure (m+1) Ω,∀ i,
      baseRepresentative (Tminus i).val x=
        max (-wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0) :
    ∃ T : Fin (m+1) → H10SpaceOn (m+1) Ω,
      (∀ᵐ x ∂domainMeasure (m+1) Ω,∀ j,
        baseRepresentative (T j).val x=
          J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) j) ∧
      ∀ᵐ x ∂domainMeasure (m+1) Ω,∀ j k,
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (T j).val x=
          fderiv ℝ J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (wkpGradientCLM (partialDerivCLM k W) x) j := by
  classical
  obtain ⟨Q,hQ,hDQ⟩ := PDE.Elliptic.Regularity.Quasilinear.exists_H1_linearizedFlux
    hΩ.isOpen hΩb hJ hLip W
  let H : H10SpaceOn (m+1) Ω := (C : ℝ) • ∑ i : Fin (m+1),(Tplus i+Tminus i)
  have hmap : wkpBaseCoordinateCLM H.val=
      (C : ℝ) • ∑ i : Fin (m+1),
        (wkpBaseCoordinateCLM (Tplus i).val+wkpBaseCoordinateCLM (Tminus i).val) := by
    simp only [H,Submodule.coe_smul,Submodule.coe_sum,Submodule.coe_add,map_smul,map_sum,map_add]
  have hc := Lp.coeFn_smul (C : ℝ) (∑ i : Fin (m+1),
    (wkpBaseCoordinateCLM (Tplus i).val+wkpBaseCoordinateCLM (Tminus i).val))
  have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin (m+1) =>
    wkpBaseCoordinateCLM (Tplus i).val+wkpBaseCoordinateCLM (Tminus i).val)
  have ha := ae_all_iff.2 (fun i : Fin (m+1) =>
    Lp.coeFn_add (wkpBaseCoordinateCLM (Tplus i).val) (wkpBaseCoordinateCLM (Tminus i).val))
  have hH : (baseRepresentative H.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] fun x => (C : ℝ) *
        ∑ i : Fin (m+1),
          (max (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0+
            max (-wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0) := by
    filter_upwards [hc,hs,ha,hplus,hminus] with x hc hs ha hp hm
    change wkpBaseCoordinateCLM H.val x=_
    rw [hmap,hc,Pi.smul_apply,smul_eq_mul,hs]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [ha i]
    change baseRepresentative (Tplus i).val x+baseRepresentative (Tminus i).val x=_
    rw [hp i,hm i]
  have hmem (j : Fin (m+1)) :
      Q j ∈ (h10SubmoduleOn (n := m+1) (Ω := Ω)).toSubmodule := by
    apply nativeC1_mem_H10_of_abs_base_dominated P H (Q j)
    filter_upwards [hQ,hH] with x hq hh
    change |wkpBaseCoordinateCLM (Q j) x| ≤ baseRepresentative H.val x
    rw [hq j,hh]
    exact cube_vanishing_lipschitz_signed_tail_bound K hK C J hLip hzero _ j
  let T : Fin (m+1) → H10SpaceOn (m+1) Ω := fun j => ⟨Q j,hmem j⟩
  exact ⟨T,hQ,hDQ⟩

end WeightedCalderon.Extension
