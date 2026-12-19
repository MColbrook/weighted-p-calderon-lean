module
public import FullHolderCoordinateJetReadings
public import PDE.FDeriv.Calculus
/-! Actual scalar readings of the closed derivative graphs determine their
literal first and second coordinate derivatives on the open domain.
No ambient extension, derivative or regularity certificate is assumed.
The proof uses true local function germs and derivative uniqueness.
Codex AI; the pinned coordinate-sum evaluation computation is reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable (X : Type*) [MetricSpace X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)

theorem fullHolder1_actual_fderiv_of_scalar_reading
    (f : FullHolder1 X n r U hU a) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hRead : EqOn F (fun y => holderScalarValue X f.val.1 (r y)) U) :
    ∀ x∈U,HasFDerivAt F
      (∑ i : Fin n,holderScalarValue X (f.val.2 i) (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  intro x hx
  have hEq : F=ᶠ[𝓝 x] (fun y => holderScalarValue X f.val.1 (r y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hRead hy
  exact (fullHolder1_hasFDerivAt X n r U hU a f hx).congr_of_eventuallyEq hEq

theorem fullHolder1_actual_coordinate_derivative
    (f : FullHolder1 X n r U hU a) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hRead : EqOn F (fun y => holderScalarValue X f.val.1 (r y)) U) :
    ∀ x∈U,∀ i : Fin n,
      PDE.partialDeriv i F x=holderScalarValue X (f.val.2 i) (r x) := by
  intro x hx i
  change fderiv ℝ F x (EuclideanSpace.single i 1)=_
  rw [(fullHolder1_actual_fderiv_of_scalar_reading X n r U hU a f F hRead x hx).fderiv]
  simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    EuclideanSpace.coe_proj,Pi.single_apply]

theorem fullHolder2_actual_coordinate_jets
    (f : FullHolder2 X n r U hU a) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hRead : EqOn F (fun y => holderScalarValue X f.val.1 (r y)) U) :
    (∀ x∈U,∀ i : Fin n,
      PDE.partialDeriv i F x=holderScalarValue X (f.val.2.1 i) (r x)) ∧
    ∀ x∈U,∀ i j : Fin n,
      PDE.partialDeriv j (PDE.partialDeriv i F) x=
        holderScalarValue X (f.val.2.2 i j) (r x) := by
  have hFirst : ∀ x∈U,∀ i : Fin n,
      PDE.partialDeriv i F x=holderScalarValue X (f.val.2.1 i) (r x) := by
    intro x hx i
    have hEq : F=ᶠ[𝓝 x] (fun y => holderScalarValue X f.val.1 (r y)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hRead hy
    have hD := (fullHolder2_hasFDerivAt X n r U hU a f hx).congr_of_eventuallyEq hEq
    change fderiv ℝ F x (EuclideanSpace.single i 1)=_
    rw [hD.fderiv]
    simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      EuclideanSpace.coe_proj,Pi.single_apply]
  refine ⟨hFirst,?_⟩
  intro x hx i j
  have hEq : PDE.partialDeriv i F=ᶠ[𝓝 x]
      (fun y => holderScalarValue X (f.val.2.1 i) (r y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hFirst y hy i
  have hD := (fullHolder2_gradient_hasFDerivAt X n r U hU a f i hx).congr_of_eventuallyEq hEq
  change fderiv ℝ (PDE.partialDeriv i F) x (EuclideanSpace.single j 1)=_
  rw [hD.fderiv]
  simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    EuclideanSpace.coe_proj,Pi.single_apply]

end WeightedCalderon.HolderBanach
end
