module

public import NativeReferenceBoundaryTailBound

/-! Entire completed reference correction with its true dimension factor.
Every transverse correction retains BOTH boundary potentials. The actual
Green cancellation and proved tail moment bound are summed over the
genuine transverse coordinates, giving exactly m, not m+1. No sign or
vanishing of either potential is assumed; the estimate is absolute.
Codex AI; attributed native completed Green/trace
and real finite sum calculus. Actual source primitive budgets are
constructed separately, before original caps/states.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_reference_boundary_sum_tail_bound {m : ℕ}
    (S P : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (R : Fin (m+1) → Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hchain : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
      ∀ i l,wkpBaseCoordinateCLM (S i) x*wkpCoordinateCLM (singleDerivIndex (m+1) l) T x=
        wkpBaseCoordinateCLM (R i l) x-wkpCoordinateCLM (singleDerivIndex (m+1) l) (P i) x)
    (CP CR K : ℝ) (hCP : 0 ≤ CP) (hCR : 0 ≤ CR) (hK : 0 ≤ K)
    (hη : ∀ x,0 ≤ η.toFun x)
    (hDη : ∀ l x,|PDE.partialDeriv l η.toFun x| ≤ K)
    (hχ : ∀ x,0 ≤ χ.toFun x) (hχ1 : ∀ x,η.toFun x ≠ 0 → χ.toFun x=1)
    (hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      ∀ i,i ≠ Fin.last m → |wkpBaseCoordinateCLM (P i) x| ≤ CP*wkpBaseCoordinateCLM T x)
    (hR : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      ∀ i,i ≠ Fin.last m → |wkpBaseCoordinateCLM (R i i) x| ≤ CR*wkpBaseCoordinateCLM T x) :
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩;
    |∑ i : Fin (m+1),if i=Fin.last m then 0 else
      ⟪trace m (R i i),trace m V2⟫_ℝ+
        2*⟪trace m (P i),trace m
          (globalTestFunctionToUpperH1Linear m ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩)⟫_ℝ| ≤
      (m : ℝ)*(CR*⟪trace m T,trace m V2⟫_ℝ+2*CP*K*⟪trace m T,trace m V⟫_ℝ) := by
  classical
  dsimp only
  let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
  let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
  let B := CR*⟪trace m T,trace m V2⟫_ℝ+2*CP*K*⟪trace m T,trace m V⟫_ℝ
  let A := fun i : Fin (m+1) =>
    ⟪trace m (R i i),trace m V2⟫_ℝ+
      2*⟪trace m (P i),trace m
        (globalTestFunctionToUpperH1Linear m ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩)⟫_ℝ
  have hi (i : Fin (m+1)) (hni : i ≠ Fin.last m) : |A i| ≤ B := by
    have hc : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        ∀ l,wkpBaseCoordinateCLM (S i) x*wkpCoordinateCLM (singleDerivIndex (m+1) l) T x=
          wkpBaseCoordinateCLM (R i l) x-wkpCoordinateCLM (singleDerivIndex (m+1) l) (P i) x :=
      hchain.mono (fun x hx h => hx h i)
    have h := native_halfspace_reference_bulk_cancellation_tail_bound (S i) T (P i) (R i)
      η χ i hni hc CP CR K hCP hCR hK hη hDη hχ hχ1
      (hP.mono (fun x hx h => hx h i hni)) (hR.mono (fun x hx h => hx h i hni))
    dsimp only at h
    rw [native_halfspace_reference_bulk_cancellation (S i) T (P i) (R i) η i hni hc] at h
    exact h
  change |∑ i : Fin (m+1),if i=Fin.last m then 0 else A i| ≤ (m : ℝ)*B
  calc
    _ ≤ ∑ i : Fin (m+1),|if i=Fin.last m then 0 else A i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (m+1),if i=Fin.last m then 0 else B := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hni : i=Fin.last m
      · simp only [hni,ite_true,abs_zero,le_refl]
      · simpa only [hni,ite_false] using hi i hni
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_ne_last,ite_false,ite_true,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,add_zero]

end WeightedCalderon.CriticalRegularity
