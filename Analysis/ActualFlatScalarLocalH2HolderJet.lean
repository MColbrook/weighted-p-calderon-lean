module
public import ActualFlatFullHessianHolder
public import ActualLocalScalarH2State
public import ActualFlatLinearScalarClosedGradientSameExponent
import Mathlib.Tactic
/-! ORIGINAL local scalar H10 law constructs a genuine H2 state and full
closed Holder two-jet with the prescribed SAME exponent. Preliminary gradient,
all tangent rows, normal Hessian, cutoff/H2 state and the common core are
DERIVED. No scalar-C1, gradient/Hessian or differentiated-PDE certificate
and no derivative of f is input. Codex AI, reusing attributed PDEAtlas
H2/locality and Root's sharp same-exponent scalar gradient gain. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

private theorem conditional_halfball_reading
    (P : E) (r : ℝ) (u v : E→ℝ)
    (h : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P r → u x=v x) :
    u =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)] v := by
  have hh := (ae_restrict_iff' isOpen_ball.measurableSet).mpr h
  simpa only [domainMeasure,Measure.restrict_restrict isOpen_ball.measurableSet,
    inter_comm] using! hh

theorem exists_actual_flat_scalar_local_H2_holder_jet
    {q : ℝ≥0∞} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (P : E) (hP : P∈HalfSpace.boundary (m+1))
    {R α Λ : ℝ} (hR : 0<R) (hα : 0<α) (hΛ : 0≤Λ)
    {Ka Kd Kf γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (aRead : Fin (m+1) → Fin (m+1) → E→ℝ)
    (haH : ∀ i j,HolderOnWith Ka γ (aRead i j) (nativeClosedUpperBall P (4*R)))
    (hPos : ∀ y∈nativeClosedUpperBall P (4*R),
      Matrix.PosDef (fun i j => aRead i j y))
    (haBound : ∀ y∈nativeClosedUpperBall P (4*R),∀ i j,‖aRead i j y‖≤Λ)
    (hEll : ∀ y∈nativeClosedUpperBall P (4*R),∀ ξ : Fin (m+1) → ℝ,
      α*∑ i,ξ i*ξ i≤∑ i,∑ j,aRead i j y*ξ j*ξ i)
    (A : Fin (m+1) → Fin (m+1) → WkpSpaceOn (m+1) 1 ∞ (HalfSpace.upper (m+1)))
    (Ca : Fin (m+1)→Fin (m+1)→ℝ≥0)
    (hLip : ∀ i j,LipschitzWith (Ca i j) (aRead i j))
    (hRep : ∀ i j,(wkpBaseCoordinateCLM (A i j) : E→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] aRead i j)
    (hUE : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (A i j)) α)
    (daRead : Fin (m+1) → Fin (m+1) → Fin (m+1) → E→ℝ)
    (hDa : ∀ k i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈nativeClosedUpperBall P (4*R) →
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j) x=daRead k i j x)
    (hDaH : ∀ k i j,HolderOnWith Kd γ (daRead k i j) (nativeClosedUpperBall P (4*R)))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (f0 : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) (f : E→ℝ)
    (hf0 : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P (4*R) → f0 x=f x)
    (hfH : HolderOnWith Kf γ f (nativeClosedUpperBall P (4*R)))
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉ball P (4*R) → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        U V=⟪f0,baseCoordCLM V⟫_ℝ) :
    ∃ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      ∃ hTrace : lowerOrderCLM (by omega : 1≤2) W∈
        wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)),
      ∃ (r : ℝ) (Cg Ch : ℝ≥0) (G : Fin (m+1)→E→ℝ)
        (H : Fin (m+1)→Fin (m+1)→E→ℝ),
        0<r ∧ r≤R/16 ∧
        (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) W) : E→ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)] baseCoordCLM U ∧
        (∀ i,G i =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)]
          derivCoordCLM i U) ∧
        (∀ i,G i =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)]
          wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (lowerOrderCLM (by omega : 1≤2) W)) ∧
        (∀ i,ContinuousOn (G i) (closure (HalfSpace.upper (m+1)∩ball P r))) ∧
        (∀ i,HolderOnWith Cg γ (G i) (closure (HalfSpace.upper (m+1)∩ball P r))) ∧
        (∀ i j,ContinuousOn (H i j) (closure (HalfSpace.upper (m+1)∩ball P r))) ∧
        (∀ i j,HolderOnWith Ch γ (H i j) (closure (HalfSpace.upper (m+1)∩ball P r))) ∧
        (∀ i j,H i j =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)]
          wkpCoordinateCLM (singleDerivIndex (m+1) j) (h2FirstDerivativeFamily W i)) ∧
        ∀ Z : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
          (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
            x∉ball P r → baseCoordCLM Z x=0) →
          variableCoeffForm
            (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
            ⟨lowerOrderCLM (by omega : 1≤2) W,hTrace⟩ Z=⟪f0,baseCoordCLM Z⟫_ℝ := by
  classical
  have hfSmall : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P R → f0 x=f x := by
    filter_upwards [hf0] with x hx hxB
    apply hx
    have hd : dist x P<R := hxB
    change dist x P<4*R
    linarith
  obtain ⟨rg,Cg,G,hrg,hrgR,hGC,hGAE,hGH⟩ :=
    exists_actual_flat_linear_scalar_closed_gradient_same_exponent hq2 hq
      P hP hR hα hΛ hγ0 hγ1 aRead haH hPos haBound hEll
      (fun i j => wkpBaseCoordinateCLM (A i j)) hRep U f0 f hfSmall hfH hWeak
  obtain ⟨V,ρ,W,hV,hPV,hVO,_hSupp,_hOne,hTrace,_hLow,hBase,hDeriv,hLocal,_hTangents⟩ :=
    exists_actual_local_scalar_H2_state_near_compact A aRead Ca hLip hRep hUE hα
      U f0 (ball P (4*R)) isOpen_ball hWeak {P} isCompact_singleton (by
        intro x hx
        rcases mem_singleton_iff.mp hx with rfl
        exact mem_ball_self (by positivity))
  have hP_V : P∈V := hPV (by simp)
  obtain ⟨ε,hε,hεRoom⟩ := Metric.mem_nhds_iff.mp
    ((hV.inter isOpen_ball).mem_nhds ⟨hP_V,mem_ball_self hrg⟩)
  let S : ℝ := min ε R/8
  have hS : 0<S := div_pos (lt_min hε hR) (by norm_num)
  have hSε : 4*S<ε := by
    have hb := min_le_left ε R
    dsimp only [S]
    linarith
  have hSR : S≤R/8 := div_le_div_of_nonneg_right (min_le_right ε R) (by norm_num)
  have hS4R : 4*S≤4*R := by linarith
  have hSmall : ball P (4*S)⊆V∩ball P rg := by
    intro x hx
    apply hεRoom
    have hd : dist x P<4*S := hx
    change dist x P<ε
    linarith
  have hNativeSub : nativeClosedUpperBall P (4*S)⊆nativeClosedUpperBall P (4*R) := by
    intro x hx
    exact ⟨hx.1,mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hx.2) hS4R)⟩
  have hGradSub : nativeClosedUpperBall P (4*S)⊆
      closure (HalfSpace.upper (m+1)∩ball P rg) := by
    intro x hx
    simpa only [inter_comm] using
      actual_open_ball_closed_upper_subset_halfball_closure P rg
        ⟨(hSmall hx.2).2,hx.1⟩
  have hGCond (j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P rg → G j x=derivCoordCLM j U x := by
    apply (ae_restrict_iff' isOpen_ball.measurableSet).mp
    simpa only [domainMeasure,Measure.restrict_restrict isOpen_ball.measurableSet,
      inter_comm] using! hGAE j
  have hWG (j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈nativeClosedUpperBall P (4*S) →
          wkpCoordinateCLM (singleDerivIndex (m+1) j)
            (lowerOrderCLM (by omega : 1≤2) W) x=G j x := by
    filter_upwards [hDeriv j,hGCond j] with x hd hg hx
    change derivCoordCLM j ⟨lowerOrderCLM (by omega : 1≤2) W,hTrace⟩ x=G j x
    exact (hd (hSmall hx.2).1).trans (hg (hSmall hx.2).2).symm
  have hAR (i j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈nativeClosedUpperBall P (4*S) →
          wkpBaseCoordinateCLM (A i j) x=aRead i j x := by
    filter_upwards [hRep i j] with x hx _
    exact hx
  have hDR (k i j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈nativeClosedUpperBall P (4*S) →
          wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j) x=daRead k i j x := by
    filter_upwards [hDa k i j] with x hx hxS
    exact hx (hNativeSub hxS)
  have hfS : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P (4*S) → f0 x=f x := by
    filter_upwards [hf0] with x hx hxS
    exact hx (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hxS) hS4R))
  have hWeakW : ∀ Z : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉ball P (4*S) → baseCoordCLM Z x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) W,hTrace⟩ Z=⟪f0,baseCoordCLM Z⟫_ℝ := by
    intro Z hZ
    apply hLocal Z
    filter_upwards [hZ] with x hx hout
    exact hx (fun hin => hout (hSmall hin).1)
  obtain ⟨r,Ch,H,hr,hrS,hHC,hHH,hHAE⟩ :=
    exists_actual_flat_full_hessian_holder hq2 hq P hP hS hα hΛ hγ0 hγ1 aRead
      (fun i j => (haH i j).mono hNativeSub)
      (fun y hy => hPos y (hNativeSub hy))
      (fun y hy => haBound y (hNativeSub hy))
      (fun y hy => hEll y (hNativeSub hy))
      A hAR daRead hDR (fun k i j => (hDaH k i j).mono hNativeSub)
      W hTrace G hWG (fun j => (hGH j).mono hGradSub) f0 f hfS
      (hfH.mono hNativeSub) hWeakW
  have hr4S : r≤4*S := by linarith
  have hFinalSmall : ball P r⊆V∩ball P rg := by
    intro x hx
    exact hSmall (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hx) hr4S))
  have hFinalSub : HalfSpace.upper (m+1)∩ball P r⊆HalfSpace.upper (m+1)∩ball P rg :=
    fun x hx => ⟨hx.1,(hFinalSmall hx.2).2⟩
  refine ⟨W,hTrace,r,Cg,Ch,G,H,hr,by linarith,?_,?_,?_,?_,?_,hHC,hHH,hHAE,?_⟩
  · change (baseCoordCLM ⟨lowerOrderCLM (by omega : 1≤2) W,hTrace⟩ : E→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)] baseCoordCLM U
    apply conditional_halfball_reading
    filter_upwards [hBase] with x hx hxB
    exact hx (hFinalSmall hxB).1
  · intro j
    exact ae_restrict_of_ae_restrict_of_subset hFinalSub (hGAE j)
  · intro j
    apply conditional_halfball_reading
    filter_upwards [hDeriv j,hGCond j] with x hd hg hxB
    change G j x=derivCoordCLM j ⟨lowerOrderCLM (by omega : 1≤2) W,hTrace⟩ x
    exact (hg (hFinalSmall hxB).2).trans (hd (hFinalSmall hxB).1).symm
  · intro j
    exact (hGC j).mono (closure_mono hFinalSub)
  · intro j
    exact (hGH j).mono (closure_mono hFinalSub)
  · intro Z hZ
    apply hLocal Z
    filter_upwards [hZ] with x hx hout
    exact hx (fun hin => hout (hFinalSmall hin).1)
end WeightedCalderon.CriticalRegularity
