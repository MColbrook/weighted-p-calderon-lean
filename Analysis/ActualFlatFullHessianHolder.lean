module
public import ActualFlatTangentialHessianHolder
public import ActualFiniteTangentialHessianFamily
public import ActualLocalFullHessianHolder
import Mathlib.Tactic
/-! Original scalar PDE + genuine H2 trace + same-exponent coefficient,
gradient and scalar readings construct the ENTIRE actual Hessian with the
SAME prescribed exponent on a true closed halfball. All tangent states/rows,
finite common room, positive normal diagonal and normal entry are derived.
No Hessian or differentiated-PDE certificate and no derivative of f is input.
Codex AI, reusing Root's actual tangent gain and attributed native H2 calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

private theorem restrict_closed_halfball_reading
    (P : E) {r R : ℝ} (hrR : r≤R) (u v : E→ℝ)
    (hRead : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈nativeClosedUpperBall P R → u x=v x) :
    u =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)] v := by
  have hMem : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈HalfSpace.upper (m+1) :=
    ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet
  have hCond : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P r → u x=v x := by
    filter_upwards [hRead,hMem] with x hx hu hb
    apply hx
    refine ⟨?_,(mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hb) hrR))⟩
    change 0≤x (PDE.Common.lastIndex (n := m+1))
    exact le_of_lt hu
  have hAE := (ae_restrict_iff' isOpen_ball.measurableSet).mpr hCond
  simpa only [domainMeasure,Measure.restrict_restrict isOpen_ball.measurableSet,
    inter_comm] using! hAE

theorem exists_actual_flat_full_hessian_holder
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
    (daRead : Fin (m+1) → Fin (m+1) → Fin (m+1) → E→ℝ)
    (hDa : ∀ k i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈nativeClosedUpperBall P (4*R) →
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j) x=daRead k i j x)
    (hDaH : ∀ k i j,HolderOnWith Kd γ (daRead k i j) (nativeClosedUpperBall P (4*R)))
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
    ∃ (r : ℝ) (C : ℝ≥0) (H : Fin (m+1)→Fin (m+1)→E→ℝ),
      0<r ∧ r≤R/16 ∧
      (∀ i j,ContinuousOn (H i j) (closure (HalfSpace.upper (m+1)∩ball P r))) ∧
      (∀ i j,HolderOnWith C γ (H i j) (closure (HalfSpace.upper (m+1)∩ball P r))) ∧
      ∀ i j,H i j =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (h2FirstDerivativeFamily U i) := by
  classical
  have hLocal (t : {i : Fin (m+1) // i≠Fin.last m}) :
      ∃ (r : ℝ) (C : ℝ≥0) (H : Fin (m+1)→E→ℝ),
        0<r ∧
        (∀ j,HolderOnWith C γ (H j) (closure (HalfSpace.upper (m+1)∩ball P r))) ∧
        ∀ j,H j =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)]
          wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM t.val U) := by
    obtain ⟨T,hT,r,C,H,hr,_hrR,_hHC,hHAE,hHH⟩ :=
      exists_actual_flat_tangential_hessian_holder hq2 hq P hP hR hα hΛ hγ0 hγ1
        aRead haH hPos haBound hEll A hARead t.val t.property
        (daRead t.val) (hDa t.val) (hDaH t.val) U hTrace G hGRead hGH f0 f hf0 hfH hWeak
    refine ⟨r,C,H,hr,hHH,?_⟩
    intro j
    rw [←hT]
    exact hHAE j
  obtain ⟨r,Kh,H,hr,hrR,hHH,hHRead⟩ :=
    exists_actual_finite_tangential_hessian_holder_family P hR γ U hLocal
  have hr4 : r≤4*R := by linarith
  have hSub : nativeClosedUpperBall P r⊆nativeClosedUpperBall P (4*R) := by
    intro x hx
    exact ⟨hx.1,(mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hx.2) hr4))⟩
  have hAR (i j : Fin (m+1)) :
      (wkpBaseCoordinateCLM (A i j) : E→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)] aRead i j :=
    restrict_closed_halfball_reading P hr4 _ _ (hARead i j)
  have hDR (i j : Fin (m+1)) :
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) (A i j) : E→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)] daRead i i j :=
    restrict_closed_halfball_reading P hr4 _ _ (hDa i i j)
  have hGR (j : Fin (m+1)) :
      (wkpBaseCoordinateCLM (h2FirstDerivativeFamily U j) : E→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)] G j := by
    rw [h2FirstDerivativeFamily_base]
    exact restrict_closed_halfball_reading P hr4 _ _ (hGRead j)
  have hfCond : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈nativeClosedUpperBall P (4*R) → f0 x=f x := by
    filter_upwards [hf0] with x hx hxc
    exact hx hxc.2
  have hfR := restrict_closed_halfball_reading P hr4 f0 f hfCond
  have hWeakR : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∉ball P r → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=⟪f0,baseCoordCLM V⟫_ℝ := by
    intro V hV
    apply hWeak V
    filter_upwards [hV] with x hx hout
    exact hx (fun hin => hout ((mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hin) hr4))))
  have hNormal : ∀ x∈nativeClosedUpperBall P r,
      α≤aRead (Fin.last m) (Fin.last m) x := by
    intro x hx
    have hu := hEll x (hSub hx) (Pi.single (Fin.last m) (1 : ℝ))
    simpa [Pi.single_apply] using hu
  obtain ⟨C,J,hJC,hJH,hJAE⟩ := exists_actual_local_full_hessian_holder
    P hP hr A U hTrace f0 hWeakR aRead (fun i j => daRead i i j) G f H
    hAR hDR hGR hfR hHRead hγ0 (fun i j => (haH i j).mono hSub)
    (fun i j => (hDaH i i j).mono hSub) (fun j => (hGH j).mono hSub)
    (hfH.mono hSub) hHH α hα hNormal
  refine ⟨r/2,C,J,by positivity,?_,hJC,hJH,hJAE⟩
  linarith
end WeightedCalderon.CriticalRegularity
