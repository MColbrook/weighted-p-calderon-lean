module
public import ActualNativeClosedScalarJet
public import SourceExtension
/-! Actual L2 source classes from a reading continuous on the true
compact closure. Tietze and a genuine plateau cutoff are constructed;
there is no ambient extension or integrability certificate input.
Pinned Mathlib compact-support MemLp and reviewed real-extension/
cutoff parents are reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_L2_of_closed_continuous_reading
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContinuousOn f (closure Ω)) :
    ∃ F : DerivLp n 2 Ω,
      (F : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f := by
  obtain ⟨w,hw,hRead⟩ :=
    exists_actual_continuous_real_extension (closure Ω) isClosed_closure f hf
  obtain ⟨χ,V,hχ,hχc,_hχU,hV,hKV,_hVU,hOne,_hRange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (closure Ω) univ hBound.isCompact_closure isOpen_univ (subset_univ _)
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x => χ x*w x
  have hq : Continuous q := hχ.continuous.mul hw
  have hqc : HasCompactSupport q := HasCompactSupport.mul_right hχc
  have hMem : MemLp q 2 (domainMeasure n Ω) :=
    (hq.memLp_of_hasCompactSupport hqc (μ := volume)).mono_measure
      Measure.restrict_le_self
  refine ⟨hMem.toLp q,?_⟩
  filter_upwards [hMem.coeFn_toLp,ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  exact hx.trans ((by
    dsimp only [q]
    rw [hOne (hKV (subset_closure hxΩ)),one_mul] : q x=w x).trans
      (hRead (subset_closure hxΩ)))

end WeightedCalderon.CriticalRegularity
