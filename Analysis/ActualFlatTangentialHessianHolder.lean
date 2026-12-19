module
public import ActualNativeScalarCommutatorReading
public import ActualFlatScalarCommutatorHolder
public import ActualSmoothDomainPrescribedGradientFlatEntry
import Mathlib.Tactic
/-! An actual H2 zero-trace state and original local scalar PDE give
actual tangential Hessian rows Holder with the SAME prescribed exponent.
The tangent H10 state and its complete commutator force are constructed.
Only the original scalar source, actual first-gradient/coefficient-
derivative readings and their same-exponent Holder bounds are used.
No derivative of f, differentiated PDE or Hessian certificate is supplied.
Pinned PDEAtlas trace/product/weak mixed derivatives and the reviewed
sharp flat gradient theorem are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_flat_tangential_hessian_holder
    {q : ℝ≥0∞} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (P : E) (hP : P∈HalfSpace.boundary (m+1))
    {R α Λ : ℝ} (hR : 0<R) (hα : 0<α) (hΛ : 0≤Λ)
    {Ka Kd Kg Kf γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (aRead : Fin (m+1) → Fin (m+1) → E→ℝ)
    (haH : ∀ i j,HolderOnWith Ka γ (aRead i j) (nativeClosedUpperBall P (4*R)))
    (hPos : ∀ y∈nativeClosedUpperBall P (4*R),
      Matrix.PosDef (fun i j => aRead i j y))
    (haBound : ∀ y∈nativeClosedUpperBall P (4*R),∀ i j,‖aRead i j y‖≤Λ)
    (hEll : ∀ y∈nativeClosedUpperBall P (4*R),∀ ξ : Fin (m+1) → ℝ,
      α*∑ i,ξ i*ξ i≤∑ i,∑ j,aRead i j y*ξ j*ξ i)
    (A : Fin (m+1) → Fin (m+1) → WkpSpaceOn (m+1) 1 ∞ (HalfSpace.upper (m+1)))
    (hARead : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈nativeClosedUpperBall P (4*R) → wkpBaseCoordinateCLM (A i j) x=aRead i j x)
    (k : Fin (m+1)) (hk : k≠PDE.Common.lastIndex (n := m+1))
    (daRead : Fin (m+1) → Fin (m+1) → E→ℝ)
    (hDa : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈nativeClosedUpperBall P (4*R) →
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j) x=daRead i j x)
    (hDaH : ∀ i j,HolderOnWith Kd γ (daRead i j) (nativeClosedUpperBall P (4*R)))
    (U : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)))
    (G : Fin (m+1) → E→ℝ)
    (hGRead : ∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈nativeClosedUpperBall P (4*R) →
        wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (lowerOrderCLM (by omega : 1≤2) U) x=G j x)
    (hGH : ∀ j,HolderOnWith Kg γ (G j) (nativeClosedUpperBall P (4*R)))
    (f0 : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) (f : E→ℝ)
    (hf0 : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P (4*R) → f0 x=f x)
    (hfH : HolderOnWith Kf γ f (nativeClosedUpperBall P (4*R)))
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉ball P (4*R) → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=⟪f0,baseCoordCLM V⟫_ℝ) :
    ∃ T : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))=partialDerivCLM k U ∧
      ∃ (r : ℝ) (C : ℝ≥0) (H : Fin (m+1) → E→ℝ),
        0<r ∧ r≤R/16 ∧
        (∀ j,ContinuousOn (H j) (closure (HalfSpace.upper (m+1)∩ball P r))) ∧
        (∀ j,H j =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)]
          wkpCoordinateCLM (singleDerivIndex (m+1) j)
            (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
        ∀ j,HolderOnWith C γ (H j) (closure (HalfSpace.upper (m+1)∩ball P r)) := by
  classical
  have hWeakVector : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉ball P (4*R) → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=
          (∑ i,⟪wkpBaseCoordinateCLM
            (0 : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))),derivCoordCLM i V⟫_ℝ)+
              ⟪f0,baseCoordCLM V⟫_ℝ := by
    intro V hV
    simpa only [map_zero,inner_zero_left,Finset.sum_const_zero,zero_add]
      using hWeak V hV
  have hComm := exists_actual_local_linear_tangential_commutator A
    (fun _ => 0) U hTrace (ball P (4*R)) isOpen_ball f0 hWeakVector k hk
  dsimp only at hComm
  obtain ⟨fbar,hbar,hbarAE,T,hT,S,hS,hEq⟩ := hComm
  have hbarCond : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P (4*R) → fbar x=f0 x := by
    apply (ae_restrict_iff' isOpen_ball.measurableSet).mp
    simpa only [domainMeasure,Measure.restrict_restrict isOpen_ball.measurableSet,
      inter_comm] using! hbarAE
  have hbarRead : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈nativeClosedUpperBall P (4*R) → fbar x=f x := by
    filter_upwards [hbarCond,hf0] with x hb hf hx
    exact (hb hx.2).trans (hf hx.2)
  let Sr (i : Fin (m+1)) (x : E) :=
    -(∑ j,daRead i j x*G j x)-(if i=k then f x else 0)
  have hSFormula (i : Fin (m+1)) :
      S i=-(∑ j,wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j) •
        wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (lowerOrderCLM (by omega : 1≤2) U))-(if i=k then fbar else 0) := by
    simpa only [map_zero,zero_sub] using hS i
  have hSr : ∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈nativeClosedUpperBall P (4*R) → S i x=Sr i x := by
    intro i
    rw [hSFormula i]
    exact actual_native_scalar_commutator_reading (nativeClosedUpperBall P (4*R))
      (fun i j => wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j))
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j)
        (lowerOrderCLM (by omega : 1≤2) U))
      fbar daRead G f hDa hGRead hbarRead k i
  obtain ⟨Cs,hSH⟩ := exists_actual_flat_scalar_commutator_holder
    P hP (show 0<4*R by positivity) daRead G f hDaH hGH hfH k
  obtain ⟨r,C,H,hr,hrR,hHC,hHAE,hHH⟩ :=
    exists_actual_flat_closed_gradient_of_local_representatives
      hq2 hq P hP hR hα hΛ hγ0 hγ1 aRead haH hPos haBound hEll
      (fun i j => wkpBaseCoordinateCLM (A i j)) hARead T S Sr hSr hSH
      (fun V _ => hEq V)
  exact ⟨T,hT,r,C,H,hr,hrR,hHC,hHAE,hHH⟩

end WeightedCalderon.CriticalRegularity
