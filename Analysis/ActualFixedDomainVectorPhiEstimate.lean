module
public import ActualUniformPhysicalVectorPhi
public import ActualVectorPhiLocality
public import ActualSupportedCommonHigherSobolevExtension
public import ActualCommonSobolevScaledOperator
public import PDE.DistributionTheory.TestFunction.CompactCutoff
/-! Literal D139 on the fixed smooth domain. ONE actual extension precedes h;
the vector has ALL weak rows through k+1 and the squared-sum Hilbert norm.
ANY original C1 reading is retained by open-domain AE uniqueness and derivative
locality. No coefficient/extension/flux certificate. Codex AI; accepted parents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open WeightedCalderon.Friedrichs WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_fixed_domain_vector_Phi_estimate
    {n : ℕ} (D : SmoothBoundedDomain (n+2))
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n+2)×ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n+2)×ℝ → ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n+2) → ℝ) (hc : ContDiff ℝ ∞ c) :
    ∃ epsilon : ℝ,0 < epsilon ∧ epsilon < C.radius ∧ epsilon ≤ 1 ∧
      ∀ k : ℕ,∀ hk : ((n+2 : ℕ) : ℝ) < 2*((k+1 : ℕ) : ℝ),
      3+(n+2)/2 ≤ k+2 →
      ∃ E : WkpSpaceOn (n+2) (k+2) 2 D.carrier →L[ℝ] WholeHk (n+2) (k+2),
      ∃ CE CP delta : ℝ,0 < CE ∧ 0 < CP ∧ 0 < delta ∧ delta ≤ 1 ∧
        (restrictCLM D.carrier.isOpen.measurableSet
          (subset_univ (D.carrier : Set (Space (n+2))))).comp E =
            ContinuousLinearMap.id ℝ (WkpSpaceOn (n+2) (k+2) 2 D.carrier) ∧
        (∀ h : ℝ,0 < h → h ≤ 1 →
          ∀ U : WkpSpaceOn (n+2) (k+2) 2 D.carrier,
            scaledHilbertNorm h (E U) ≤ CE*localScaledHilbertNorm h U) ∧
        ∀ h : ℝ,∀ hh : 0 < h,h ≤ epsilon → ∀ hs : |h| < C.radius,
          ∃ Phi : WkpSpaceOn (n+2) (k+2) 2 D.carrier →
            Fin (n+2) → WkpSpaceOn (n+2) (k+1) 2 D.carrier,
            (∀ i,Phi 0 i=0) ∧
            (∀ U V : WkpSpaceOn (n+2) (k+2) 2 D.carrier,
              h^(-((n+2 : ℕ) : ℝ)/2)*
                (localScaledHilbertNorm h U+localScaledHilbertNorm h V) ≤ delta →
              Real.sqrt (∑ i : Fin (n+2),
                (localScaledHilbertNorm h (Phi U i-Phi V i))^2) ≤
                CP*h^(-((n+2 : ℕ) : ℝ)/2)*
                  (localScaledHilbertNorm h U+localScaledHilbertNorm h V)*
                    localScaledHilbertNorm h (U-V)) ∧
            (∀ U : WkpSpaceOn (n+2) (k+2) 2 D.carrier,
              ∃ u : Space (n+2) → ℝ,ContDiff ℝ 2 u ∧
                u=ᵐ[domainMeasure (n+2) D.carrier] baseRepresentative U) ∧
            ∀ U : WkpSpaceOn (n+2) (k+2) 2 D.carrier,
              h^(-((n+2 : ℕ) : ℝ)/2)*localScaledHilbertNorm h U ≤ delta →
              ∀ u : Space (n+2) → ℝ,ContDiff ℝ 1 u →
              u=ᵐ[domainMeasure (n+2) D.carrier] baseRepresentative U →
              ∀ i : Fin (n+2),
                baseRepresentative (Phi U i)
                  =ᵐ[domainMeasure (n+2) D.carrier]
                fun y => actualNonlinearRemainderFluxField p hp ell theta C v M c
                  h hh.ne' hs u y i := by
  classical
  obtain ⟨chi,_hchis,hOne,_⟩ := _root_.TestFunction.exists_eq_one_on_compact
    isOpen_univ D.bounded.isCompact_closure
    (subset_univ (closure (D.carrier : Set (Space (n+2)))))
  obtain ⟨e,he,heR,he1,hFamily⟩ :=
    exists_actual_uniform_physical_vector_Phi_estimate (Ω:=D.carrier) p hp
      ell theta C v hv hvp M c chi.toFun hc chi.contDiff chi.hasCompactSupport
      (closure (D.carrier : Set (Space (n+2)))) D.bounded.isCompact_closure
      subset_closure (fun y hy => hOne y (subset_closure hy))
  refine ⟨e,he,heR,he1,?_⟩
  intro k hk hm
  obtain ⟨f,hf,hf0,L,delta,hL,hd,hd1,hFields⟩ := hFamily k hk hm
  obtain ⟨KE,_hKE,_hKEu,T0,EF,_hT,hBase,hRestriction,_hS0,_hS⟩ :=
    exists_actual_smooth_domain_supported_common_Sobolev_extension
      (d:=n+1) D (k+2) univ isOpen_univ (subset_univ _)
  obtain ⟨CE,hCE,hBound⟩ :=
    exists_actual_common_Sobolev_uniform_scaled_bound isOpen_univ T0 EF hBase
  let top : Fin (k+2+1) := ⟨k+2,by omega⟩
  let E := EF top
  let CP := 1+L*CE^2
  let dlocal := min 1 (delta/CE)
  have hCP : 0 < CP := by dsimp [CP]; positivity
  have hdl : 0 < dlocal := lt_min zero_lt_one (div_pos hd hCE)
  have hdl1 : dlocal ≤ 1 := min_le_left _ _
  have hE (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
      (U : WkpSpaceOn (n+2) (k+2) 2 D.carrier) :
      scaledHilbertNorm h (E U) ≤ CE*localScaledHilbertNorm h U := by
    exact hBound h hh.le hh1 U
  have hERead (U : WkpSpaceOn (n+2) (k+2) 2 D.carrier) :
      baseRepresentative (E U)
        =ᵐ[domainMeasure (n+2) D.carrier] baseRepresentative U := by
    have hState := DFunLike.congr_fun (hRestriction top) U
    have hRow : restrictDerivLp (subset_univ (D.carrier : Set (Space (n+2))))
        (wkpBaseCoordinateCLM (E U))=wkpBaseCoordinateCLM U :=
      congrArg wkpBaseCoordinateCLM hState
    have hr := restrictDerivLp_apply_ae
      (subset_univ (D.carrier : Set (Space (n+2))))
      (wkpBaseCoordinateCLM (E U))
    rw [hRow] at hr
    exact hr.symm
  refine ⟨E,CE,CP,dlocal,hCE,hCP,hdl,hdl1,hRestriction top,hE,?_⟩
  intro h hh hhe hs
  have hh1 : h ≤ 1 := hhe.trans he1
  obtain ⟨B,_hrows,hZero,hLip,hReader,hRead⟩ := hFields h hh hhe hs
  let PhiW := fun (U : WholeHk (n+2) (k+2)) (i : Fin (n+2)) =>
    actualUnrescaledSobolevMap h hh
      (fun A => sobolevRemainderFlux hk p 0 f hf hf0 B A i) U
  let R : WholeHk (n+2) (k+1) →L[ℝ]
      WkpSpaceOn (n+2) (k+1) 2 D.carrier :=
    restrictCLM D.carrier.isOpen.measurableSet (subset_univ _)
  let Phi := fun (U : WkpSpaceOn (n+2) (k+2) 2 D.carrier) (i : Fin (n+2)) =>
    R (PhiW (E U) i)
  have hFactor : 0 ≤ h^(-((n+2 : ℕ) : ℝ)/2) := Real.rpow_nonneg hh.le _
  have hSmallOne (U : WkpSpaceOn (n+2) (k+2) 2 D.carrier)
      (hSm : h^(-((n+2 : ℕ) : ℝ)/2)*localScaledHilbertNorm h U ≤ dlocal) :
      h^(-((n+2 : ℕ) : ℝ)/2)*scaledHilbertNorm h (E U) ≤ delta := by
    calc
      _ ≤ h^(-((n+2 : ℕ) : ℝ)/2)*(CE*localScaledHilbertNorm h U) :=
        mul_le_mul_of_nonneg_left (hE h hh hh1 U) hFactor
      _ = (h^(-((n+2 : ℕ) : ℝ)/2)*localScaledHilbertNorm h U)*CE := by ring
      _ ≤ delta := (le_div_iff₀ hCE).mp (hSm.trans (min_le_right _ _))
  refine ⟨Phi,?_,?_,?_,?_⟩
  · intro i
    change R (PhiW (E 0) i)=0
    rw [map_zero]
    have hZ : PhiW 0 i=0 := hZero i
    rw [hZ,map_zero]
  · intro U V hSm
    have hSum : scaledHilbertNorm h (E U)+scaledHilbertNorm h (E V) ≤
        CE*(localScaledHilbertNorm h U+localScaledHilbertNorm h V) := by
      nlinarith [hE h hh hh1 U,hE h hh hh1 V]
    have hDiff : scaledHilbertNorm h (E U-E V) ≤ CE*localScaledHilbertNorm h (U-V) := by
      rw [←map_sub]
      exact hE h hh hh1 _
    have hGlobal : h^(-((n+2 : ℕ) : ℝ)/2)*
        (scaledHilbertNorm h (E U)+scaledHilbertNorm h (E V)) ≤ delta := by
      calc
        _ ≤ h^(-((n+2 : ℕ) : ℝ)/2)*
          (CE*(localScaledHilbertNorm h U+localScaledHilbertNorm h V)) :=
            mul_le_mul_of_nonneg_left hSum hFactor
        _ = (h^(-((n+2 : ℕ) : ℝ)/2)*
          (localScaledHilbertNorm h U+localScaledHilbertNorm h V))*CE := by ring
        _ ≤ delta := (le_div_iff₀ hCE).mp (hSm.trans (min_le_right _ _))
    have hRest := actual_scaled_vector_Hilbert_restriction_le D.carrier.isOpen
      h hh.le (fun i => PhiW (E U) i-PhiW (E V) i)
    have hRest' : Real.sqrt (∑ i : Fin (n+2),
        (localScaledHilbertNorm h (Phi U i-Phi V i))^2) ≤
        Real.sqrt (∑ i : Fin (n+2),
          (scaledHilbertNorm h (PhiW (E U) i-PhiW (E V) i))^2) := by
      simpa only [Phi,←map_sub] using hRest
    calc
      _ ≤ L*h^(-((n+2 : ℕ) : ℝ)/2)*
          (scaledHilbertNorm h (E U)+scaledHilbertNorm h (E V))*
            scaledHilbertNorm h (E U-E V) :=
        hRest'.trans (hLip (E U) (E V) hGlobal)
      _ ≤ L*h^(-((n+2 : ℕ) : ℝ)/2)*
          (CE*(localScaledHilbertNorm h U+localScaledHilbertNorm h V))*
            (CE*localScaledHilbertNorm h (U-V)) := by
        have ht := mul_le_mul_of_nonneg_left hSum (mul_nonneg hL hFactor)
        have ht0 : 0 ≤ L*h^(-((n+2 : ℕ) : ℝ)/2)*
            (CE*(localScaledHilbertNorm h U+localScaledHilbertNorm h V)) :=
          mul_nonneg (mul_nonneg hL hFactor)
            (mul_nonneg hCE.le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        exact mul_le_mul ht hDiff (Real.sqrt_nonneg _) ht0
      _ = (L*CE^2)*h^(-((n+2 : ℕ) : ℝ)/2)*
          (localScaledHilbertNorm h U+localScaledHilbertNorm h V)*
            localScaledHilbertNorm h (U-V) := by ring
      _ ≤ CP*h^(-((n+2 : ℕ) : ℝ)/2)*
          (localScaledHilbertNorm h U+localScaledHilbertNorm h V)*
            localScaledHilbertNorm h (U-V) := by
        have hCoef : L*CE^2 ≤ CP := by dsimp [CP]; linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCoef hFactor)
            (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)
  · intro U
    obtain ⟨u,hu,hRep⟩ := hReader (E U)
    have hRepD : u=ᵐ[domainMeasure (n+2) D.carrier] baseRepresentative (E U) :=
      ae_restrict_of_ae hRep
    exact ⟨u,hu,hRepD.trans (hERead U)⟩
  · intro U hSm u hu hRep i
    obtain ⟨w,hw,hwRep⟩ := hReader (E U)
    have hwD : w=ᵐ[domainMeasure (n+2) D.carrier] baseRepresentative (E U) :=
      ae_restrict_of_ae hwRep
    have hwLocal : w=ᵐ[domainMeasure (n+2) D.carrier] baseRepresentative U :=
      hwD.trans (hERead U)
    have hEq := actual_remainderFlux_eqOn_of_ae_eq p hp ell theta C v M c h hh.ne' hs
      (D.carrier : Set (Space (n+2))) D.carrier.isOpen w u
      hw.continuous.continuousOn hu.continuous.continuousOn
      (hwLocal.trans hRep.symm)
    have hReadW := hRead (E U) (hSmallOne U hSm) w (hw.of_le (by norm_num)) hwRep i
    have hRest := restrictDerivLp_apply_ae
      (subset_univ (D.carrier : Set (Space (n+2))))
      (wkpBaseCoordinateCLM (PhiW (E U) i))
    change baseRepresentative (Phi U i)
      =ᵐ[domainMeasure (n+2) D.carrier] baseRepresentative (PhiW (E U) i) at hRest
    filter_upwards [hRest,hReadW,ae_restrict_mem D.carrier.isOpen.measurableSet]
      with y hR hW hy
    exact hR.trans (hW.trans (congrArg (fun z : Space (n+2) => z i) (hEq hy)))

end WeightedCalderon.Nonlinear
end
