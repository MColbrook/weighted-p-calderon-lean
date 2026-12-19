module
public import HalfspaceLevelCutoff

/-! True squared-cutoff upper-tail H10 tests from an actual trace upper bound.
The state U need only be actual H1; it is NOT assumed to be H10. Multiplying
U-k by the genuine squared compact cutoff makes a true H1 state even for
arbitrary real k on the infinite-volume halfspace. Actual trace multiplication,
positive-part commutation and ker(trace)=H10 construct the admissible test.
The actual base and every weak row are derived including at the threshold
and zeros of the cutoff. No continuous gradient, tail/trace/test certificate,
finite atlas or PDE beyond-boundary extension is assumed.
Reuse: attributed actual PDEAtlas graph, reflection, trace and Stampacchia
proofs through the checked assemblies; new assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

 theorem halfspace_positive_levelCutoff_mem_H10 {m : ℕ}
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hψ : ∀ y : EuclideanSpace ℝ (Fin m),0 ≤ ψ.toFun (joinTangentialNormal (y,0)))
    (k : ℝ) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k) :
    halfspacePositivePart (halfspaceLevelCutoff ψ k U) ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
  apply (halfspacePositivePart_mem_H10_iff_trace_nonpos _).mpr
  filter_upwards [halfspaceLevelCutoff_trace_ae ψ k U,htrace] with y hy ht
  rw [hy]
  exact mul_nonpos_of_nonneg_of_nonpos (hψ y) (sub_nonpos.mpr ht)

 theorem squaredCutoff_classical_derivative {n : ℕ}
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    PDE.iteratedPartialDeriv [i] (squaredCutoff η).toFun x=
      2*η.toFun x*PDE.iteratedPartialDeriv [i] η.toFun x := by
  change PDE.partialDeriv i (fun y => η.toFun y*η.toFun y) x=
    2*η.toFun x*PDE.partialDeriv i η.toFun x
  rw [PDE.partialDeriv_mul (i := i) (f := η.toFun) (g := η.toFun) (η.contDiff.differentiable (by simp) x)
    (η.contDiff.differentiable (by simp) x)]
  ring

 theorem exists_halfspace_H10_squaredCutoff_tail {m : ℕ}
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (k : ℝ) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k) :
    ∃ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (wkpBaseCoordinateCLM v.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          (fun x => η.toFun x^2*max (wkpBaseCoordinateCLM U x-k) 0) ∧
      ∀ i : Fin (m+1),
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) v.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
            fun x => if k < wkpBaseCoordinateCLM U x then
              η.toFun x^2*wkpCoordinateCLM (singleDerivIndex (m+1) i) U x+
                2*η.toFun x*PDE.iteratedPartialDeriv [i] η.toFun x*(wkpBaseCoordinateCLM U x-k)
              else 0 := by
  let S := halfspaceLevelCutoff (squaredCutoff η) k U
  have hψ : ∀ y : EuclideanSpace ℝ (Fin m),0 ≤ (squaredCutoff η).toFun (joinTangentialNormal (y,0)) := by
    intro y
    exact mul_self_nonneg (η.toFun (joinTangentialNormal (y,0)))
  let v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
    ⟨halfspacePositivePart S,halfspace_positive_levelCutoff_mem_H10 (squaredCutoff η) hψ k U htrace⟩
  refine ⟨v,?_,fun i => ?_⟩
  · filter_upwards [halfspacePositivePart_base_ae S,halfspaceLevelCutoff_base_ae (squaredCutoff η) k U]
      with x hp hs
    change wkpBaseCoordinateCLM (halfspacePositivePart S) x=_
    rw [hp,hs]
    change max ((η.toFun x*η.toFun x)*(wkpBaseCoordinateCLM U x-k)) 0=
      η.toFun x^2*max (wkpBaseCoordinateCLM U x-k) 0
    by_cases h : 0 ≤ wkpBaseCoordinateCLM U x-k
    · rw [max_eq_left h,max_eq_left (mul_nonneg (mul_self_nonneg _) h)]
      ring
    · rw [max_eq_right (le_of_not_ge h),max_eq_right
        (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (le_of_not_ge h))]
      ring
  · filter_upwards [halfspacePositivePart_derivative_ae S i,
      halfspaceLevelCutoff_base_ae (squaredCutoff η) k U,
      halfspaceLevelCutoff_derivative_ae (squaredCutoff η) k U i] with x hp hb hd
    change wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspacePositivePart S) x=_
    rw [hp,hb,hd,squaredCutoff_classical_derivative]
    change (if 0 < (η.toFun x*η.toFun x)*(wkpBaseCoordinateCLM U x-k) then
      (η.toFun x*η.toFun x)*wkpCoordinateCLM (singleDerivIndex (m+1) i) U x+
        2*η.toFun x*PDE.iteratedPartialDeriv [i] η.toFun x*(wkpBaseCoordinateCLM U x-k)
      else 0)=_
    by_cases hη : η.toFun x=0
    · simp [hη]
    · have hpos : 0 < η.toFun x*η.toFun x := mul_self_pos.mpr hη
      have hc : 0 < (η.toFun x*η.toFun x)*(wkpBaseCoordinateCLM U x-k) ↔
          k < wkpBaseCoordinateCLM U x := by rw [mul_pos_iff_of_pos_left hpos,sub_pos]
      simp only [hc]
      split_ifs <;> ring

end WeightedCalderon.Extension
