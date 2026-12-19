module
public import FullHolderSmoothNoncriticalBackground
public import FullHolderCoordinateJetReadings
public import PDE.FDeriv.Calculus
/-! A true smooth ambient scalar constructs a full closed C2alpha jet,
with all actual first and second derivative readings. No ambient Holder
jet or derivative certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000

theorem exists_actual_fullHolder2_of_smooth_scalar
    {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (hK : IsCompact (closure U))
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ ∞ F) :
    ∃ f : FullHolder2 (closure U) n r U hU a,
      (∀ x : closure U,holderScalarValue (closure U) f.val.1 x=F x) ∧
      (∀ (i : Fin n) (x : closure U),
        holderScalarValue (closure U) (f.val.2.1 i) x=PDE.partialDeriv i F x) ∧
      (∀ (i j : Fin n) (x : closure U),
        holderScalarValue (closure U) (f.val.2.2 i j) x=
          PDE.partialDeriv j (PDE.partialDeriv i F) x) := by
  classical
  have hPart (i : Fin n) : ContDiff ℝ ∞ (PDE.partialDeriv i F) := by
    exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hPart2 (i j : Fin n) :
      ContDiff ℝ ∞ (PDE.partialDeriv j (PDE.partialDeriv i F)) := by
    exact ((hPart i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  obtain ⟨f,hf⟩ := exists_holderScalar_of_smooth_near_compact
    (closure U) univ hK isOpen_univ (subset_univ _) a ha0 ha1 F hF.contDiffOn
  have hG (i : Fin n) := exists_holderScalar_of_smooth_near_compact
    (closure U) univ hK isOpen_univ (subset_univ _) a ha0 ha1
      (PDE.partialDeriv i F) (hPart i).contDiffOn
  choose g hg using hG
  have hH (i j : Fin n) := exists_holderScalar_of_smooth_near_compact
    (closure U) univ hK isOpen_univ (subset_univ _) a ha0 ha1
      (PDE.partialDeriv j (PDE.partialDeriv i F)) (hPart2 i j).contDiffOn
  choose H hHRead using hH
  have hDer : ∀ x∈U,HasFDerivAt (fun y => holderScalarValue (closure U) f (r y))
      (∑ i : Fin n,holderScalarValue (closure U) (g i) (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro x hx
    have heq : (fun y => holderScalarValue (closure U) f (r y))=ᶠ[𝓝 x] F := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hf (r y),hR y hy]
    have hd := (hF.differentiable (by simp) x).hasFDerivAt
    rw [PDE.fderiv_eq_sum_partialDeriv_smul_proj] at hd
    have he : (∑ i : Fin n,holderScalarValue (closure U) (g i) (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) =
        ∑ i : Fin n,PDE.partialDeriv i F x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hg i (r x),hR x hx]
    rw [he]
    exact hd.congr_of_eventuallyEq heq
  have hDerG : ∀ i : Fin n,∀ x∈U,
      HasFDerivAt (fun y => holderScalarValue (closure U) (g i) (r y))
      (∑ j : Fin n,holderScalarValue (closure U) (H i j) (r x) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro i x hx
    have heq : (fun y => holderScalarValue (closure U) (g i) (r y))=ᶠ[𝓝 x]
        PDE.partialDeriv i F := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hg i (r y),hR y hy]
    have hd := ((hPart i).differentiable (by simp) x).hasFDerivAt
    rw [PDE.fderiv_eq_sum_partialDeriv_smul_proj] at hd
    have he : (∑ j : Fin n,holderScalarValue (closure U) (H i j) (r x) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) =
        ∑ j : Fin n,PDE.partialDeriv j (PDE.partialDeriv i F) x •
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hHRead i j (r x),hR x hx]
    rw [he]
    exact hd.congr_of_eventuallyEq heq
  exact ⟨fullHolder2OfReadings (closure U) n r U hU a f g H hDer hDerG,
    hf,hg,hHRead⟩

end WeightedCalderon.HolderBanach
end
