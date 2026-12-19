module

public import HalfspaceTraceTailTesting

/-! Genuine H10 lower-tail tests from a LOCAL boundary datum lower bound.
Only the actual compact cutoff's nonzero face window needs the trace
inequality. Arbitrary real levels are localized BEFORE positive-part
composition, so no nonzero constant is asserted L2 on the halfspace.
The actual completed trace, positivity and ker(trace)=H10 prove test
admissibility; exact base and EVERY weak indicator row are retained.
This is the admissibility needed by the large-tangential-datum branch,
not a positive collar or a boundary continuity theorem.
Proof reuse: attributed Statement AI HalfspaceTraceTailTesting actual
cutoff/trace/positive-part proof and Codex analytic lower-tail negation.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000

 theorem halfspace_positive_levelCutoff_mem_H10_on_face_window {m : ℕ}
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hψ : ∀ y : EuclideanSpace ℝ (Fin m),0 ≤ ψ.toFun (joinTangentialNormal (y,0)))
    (k : ℝ) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),ψ.toFun (joinTangentialNormal (y,0)) ≠ 0 → trace m U y ≤ k) :
    halfspacePositivePart (halfspaceLevelCutoff ψ k U) ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
  apply (halfspacePositivePart_mem_H10_iff_trace_nonpos _).mpr
  filter_upwards [halfspaceLevelCutoff_trace_ae ψ k U,htrace] with y hy ht
  rw [hy]
  by_cases hz : ψ.toFun (joinTangentialNormal (y,0))=0
  · rw [hz,zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (hψ y) (sub_nonpos.mpr (ht hz))

 theorem exists_halfspace_H10_squaredCutoff_tail_on_face_window {m : ℕ}
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (k : ℝ) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 → trace m U y ≤ k) :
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
    ⟨halfspacePositivePart S,halfspace_positive_levelCutoff_mem_H10_on_face_window (squaredCutoff η) hψ k U
      (htrace.mono (fun y hy h => hy (by
        intro hz
        apply h
        change η.toFun (joinTangentialNormal (y,0))*η.toFun (joinTangentialNormal (y,0))=0
        rw [hz,zero_mul])))⟩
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

theorem exists_halfspace_H10_squaredCutoff_lower_tail_on_face_window {m : ℕ}
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (k : ℝ) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 → k ≤ trace m U y) :
    ∃ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (wkpBaseCoordinateCLM v.val : EuclideanSpace ℝ (Fin (m+1))→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          (fun x => η.toFun x^2*max (k-wkpBaseCoordinateCLM U x) 0) ∧
      ∀ i : Fin (m+1),
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) v.val :
          EuclideanSpace ℝ (Fin (m+1))→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun x => if wkpBaseCoordinateCLM U x<k then
            -(η.toFun x^2*wkpCoordinateCLM (singleDerivIndex (m+1) i) U x)+
              2*η.toFun x*PDE.iteratedPartialDeriv [i] η.toFun x*(k-wkpBaseCoordinateCLM U x)
            else 0 := by
  have hneg : ∀ᵐ y : EuclideanSpace ℝ (Fin m),
      η.toFun (joinTangentialNormal (y,0)) ≠ 0 → trace m (-U) y ≤ -k := by
    have htneg : (trace m (-U) : EuclideanSpace ℝ (Fin m) → ℝ)
        =ᵐ[volume] fun y => -(trace m U y) := by
      rw [map_neg]
      exact Lp.coeFn_neg _
    filter_upwards [htrace,htneg] with y hy hn
    intro hηy
    rw [hn]
    exact neg_le_neg (hy hηy)
  obtain ⟨v,hv,hd⟩ := exists_halfspace_H10_squaredCutoff_tail_on_face_window η (-k) (-U) hneg
  have hn : (wkpBaseCoordinateCLM (-U) : EuclideanSpace ℝ (Fin (m+1))→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => -(wkpBaseCoordinateCLM U x) := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  refine ⟨v,?_,fun i => ?_⟩
  · filter_upwards [hv,hn] with x hx hnx
    rw [hx,hnx]
    congr 1
    congr 1
    ring
  · have hdn : (wkpCoordinateCLM (singleDerivIndex (m+1) i) (-U) :
        EuclideanSpace ℝ (Fin (m+1))→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun x => -(wkpCoordinateCLM (singleDerivIndex (m+1) i) U x) := by
      rw [map_neg]
      exact Lp.coeFn_neg _
    filter_upwards [hd i,hn,hdn] with x hx hnx hdx
    rw [hx,hnx,hdx]
    simp only [neg_lt_neg_iff,neg_sub_neg]
    split_ifs <;> ring

end WeightedCalderon.CriticalRegularity
