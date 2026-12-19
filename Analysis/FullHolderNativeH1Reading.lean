module
public import FullHolderClosedDomainC1Reading
public import ActualCompactNativeFiniteForcing
public import PDE.Spaces.Sobolev.Variational.Spaces.H1
import Mathlib.Tactic
/-! Every actual full closed first jet constructs a genuine native H1 state
with the SAME scalar and EVERY weak derivative row. No zero boundary value
or ambient scalar/derivative certificate is supplied. This is the row
realization needed for the true native matrix-flux energy argument. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem fullHolder1_exists_native_H1_with_rows
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (r : EuclideanSpace ℝ (Fin n) → closure Ω)
    (hR : ∀ x∈Ω,(r x : EuclideanSpace ℝ (Fin n))=x)
    (a : ℝ) (f : FullHolder1 (closure Ω) n r Ω hΩ.isOpen a) :
    ∃ W : H1SpaceOn n Ω,
      (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω]
          (fun x => holderScalarValue (closure Ω) f.val.1 (r x)) ∧
      ∀ i : Fin n,
        (wkpCoordinateCLM (singleDerivIndex n i) W : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n Ω]
            fun x => holderScalarValue (closure Ω) (f.val.2 i) (r x) := by
  obtain ⟨F,hF,hFc,hRead,hDRead⟩ :=
    fullHolder1_exists_actual_compact_C1_scalar r hR a f
  obtain ⟨W,hRows,hBase⟩ :=
    WeightedCalderon.CriticalRegularity.exists_actual_compact_native_finite_forcing
      (Ω := Ω) F hF hFc
  refine ⟨W,?_,?_⟩
  · filter_upwards [hBase,ae_restrict_mem hΩ.isOpen.measurableSet] with x hx hxΩ
    exact hx.trans ((hRead ⟨x,subset_closure hxΩ⟩).trans
      (congrArg (holderScalarValue (closure Ω) f.val.1)
        (Subtype.ext (hR x hxΩ).symm)))
  · intro i
    have hRow :
        (wkpCoordinateCLM (singleDerivIndex n i) W : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n Ω] PDE.partialDeriv i F := by
      simpa only [singleDerivIndex_toList,PDE.iteratedPartialDeriv] using
        hRows (singleDerivIndex n i)
    filter_upwards [hRow,ae_restrict_mem hΩ.isOpen.measurableSet] with x hx hxΩ
    rw [hx]
    have hValue : PDE.partialDeriv i F x=
        holderScalarValue (closure Ω) (f.val.2 i) ⟨x,subset_closure hxΩ⟩ := by
      change fderiv ℝ F x (EuclideanSpace.single i 1)=_
      rw [hDRead ⟨x,subset_closure hxΩ⟩]
      simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
        EuclideanSpace.coe_proj,Pi.single_apply]
    exact hValue.trans
      (congrArg (holderScalarValue (closure Ω) (f.val.2 i))
        (Subtype.ext (hR x hxΩ).symm))

end WeightedCalderon.HolderBanach
end
