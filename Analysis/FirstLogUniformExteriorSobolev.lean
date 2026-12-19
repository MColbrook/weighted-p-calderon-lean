module
public import ExteriorGlobalSobolev
public import FirstLogUniformCubeGradientTests
public import LocalExteriorLogSourceBound
public import CappedGlobalDivergenceSystem
public import SourceExteriorRelativeEnergy

/-! True global exterior Sobolev STEP from only original weighted source data.
One actual cube threshold, domain-only first-log budget and Sobolev/slope
constants precede every original cap/state and test power/cap. The SAME-U
H2, both genuine nonlinear H10 test families, literal weak identity,
relative integral energy, weighted Sobolev graphs and all integrability
are constructed. Every outside step factor is independent of all caps.
No unknown gradient band, desired energy/Sobolev premise or original closure
regularity is supplied. The infinite Moser/limit passage remains separate.
Reuse attributed true native source/tail/constitutive/Sobolev proofs;
new assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 250000

 theorem exists_first_log_uniform_exterior_weighted_sobolev_step {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (J1 : ℝ) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    ∃ K S T N C : ℝ,0 < K ∧ 0 < S ∧ 0 < T ∧ 0 < N ∧ 0 < C ∧
      ∀ b : Space (m+1) → ℝ,ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x ∈ D.carrier,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f0 →
      U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
        ∀ r τ : ℝ,0 ≤ r → 0 < τ →
        ∃ G : Fin (m+1) → H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
          (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),∀ i,
            baseRepresentative (G i).val x=
              nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2) (cappedWeightedPowerMap p ε L r τ)
                (wkpGradientCLM U x) i) ∧
          (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
            (∑ i : Fin (m+1),(baseRepresentative (G i).val x)^2)=
              exteriorWeightedPowerSize p ε L (((m+1 : ℕ) : ℝ)*K^2) r τ W x) ∧
          (∀ i,MemLp (baseCoordCLM (G i)) q
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) ∧
          Integrable (cappedWeightedPowerSize p ε L r τ W)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (min 1 (p-1))^2*
            (∑ i : Fin (m+1),((eLpNorm (baseCoordCLM (G i)) q
              (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))).toReal)^2) ≤
          C^2*(2*(cappedPowerFactor p r)^2+4*T*(((m+1 : ℕ) : ℝ)*K^2+1))*
            ((m+1 : ℕ) : ℝ)*(1+((m+1 : ℕ) : ℝ)^2*(r+2*S*(((m+1 : ℕ) : ℝ)*K^2+1)))*N^2*
              (∫ x,cappedWeightedPowerSize p ε L r τ W x
                ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
  obtain ⟨C,hC,hSob⟩ := exists_global_exterior_weighted_sobolev_bound
    (by omega : 0 < m+1) D.carrier.isOpen D.bounded hq2 hq
  obtain ⟨S,hS,hRelative⟩ := exists_exterior_relative_integral_energy_bound
  obtain ⟨T,hT,hSlope⟩ := exists_smoothTransition_deriv_global_bound
  obtain ⟨K,hK,hTests⟩ := exists_first_log_uniform_cube_vanishing_gradient_tests D p hp f0 hf0 J1 hJ1
  obtain ⟨A0,hA0,hAi0⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  let N := J1+1
  have hN : 0 < N := by dsimp only [N];linarith
  refine ⟨K,S,T,N,C,hK,hS,hT,hN,hC,?_⟩
  intro b hb hbc hDb0 ε L hε hL U H hH htrace hweak
  have hDb (x : Space (m+1)) (hx : x ∈ D.carrier) : ‖gradient b x‖ ≤ N :=
    (hDb0 x hx).trans (by dsimp only [N];linarith)
  obtain ⟨W,f,B,hW,hf,hB,hBnorm,hBell,hBsym,hEquation⟩ :=
    exists_weighted_capped_global_divergence_system A0
      (fun a => (hA0 a).of_le (by simp)) (fun a => (hAi0 a).of_le (by simp))
      p ε L hp hε hL b hb hbc f0 hf0 H U hH htrace hweak
  obtain ⟨Z,hZ,hFactory⟩ := hTests b hb hDb0 ε L hε hL U H hH htrace hweak
  have hZW : Z=W := native_H2_eq_of_lower_eq D.carrier.isOpen Z W (hZ.trans hW.symm)
  subst Z
  let A := ((m+1 : ℕ) : ℝ)*K^2
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hfW : (f : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ⟪cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),gradient b x⟫_ℝ := by
    simpa only [hW] using hf
  refine ⟨W,hW,?_⟩
  intro r τ hr hτ
  let J0 := (cappedRegularizedFlux (r+2) 1 1 τ : Space (m+1) → Space (m+1))
  have hJ0 : ContDiff ℝ ∞ J0 := cappedRegularizedFlux_contDiff (r+2) 1 1 τ (by norm_num) hτ
  obtain ⟨C0,hLip0⟩ := exists_lipschitz_nativeExteriorFlux A hA J0 hJ0
    (cappedRegularizedFlux_lipschitz (r+2) 1 1 τ (by linarith) (by norm_num) (by norm_num) hτ)
  obtain ⟨V,hV,hDV⟩ := hFactory C0 (nativeExteriorFlux A J0)
    ((nativeExteriorFlux_smooth A J0 hJ0).of_le (by simp)) hLip0
      (fun z hz => nativeExteriorFlux_zero_on_cube K hK.le J0 z hz)
  have hIdentity := exterior_weak_testing_integral_identity p ε L A r τ hε hL hτ W B f
    (by simpa only [hW] using hB) hEquation V (by simpa only [hW] using hDV)
  obtain ⟨hP,hLoad,hId⟩ := hIdentity
  obtain ⟨hEnergy,hCost,hRelativeEstimate⟩ := hRelative p ε L A r τ hp hε hL hA hr hτ W f hP hLoad hId
  have hLog := exterior_normalized_log_source_integral_le_on_domain D.carrier.isOpen D.bounded
    p ε L r τ hp hε hL hr hτ W b N hN.le hDb f hfW
  have hEC : 0 ≤ ((m+1 : ℕ) : ℝ)*(1+((m+1 : ℕ) : ℝ)^2*(r+2*S*(A+1))) := by positivity
  have hEnergyEstimate := hRelativeEstimate.trans (mul_le_mul_of_nonneg_left hLog hEC)
  let J1 := (cappedWeightedPowerMap p ε L r τ : Space (m+1) → Space (m+1))
  have hJ1 : ContDiff ℝ ∞ J1 := cappedWeightedPowerMap_contDiff p ε L r τ hε hL hτ
  obtain ⟨C1,hLip1⟩ := exists_lipschitz_nativeExteriorFlux A hA J1 hJ1
    (cappedWeightedPowerMap_lipschitz p ε L r τ hp hε hL hr hτ)
  obtain ⟨G,hG,hDG⟩ := hFactory C1 (nativeExteriorFlux A J1)
    ((nativeExteriorFlux_smooth A J1 hJ1).of_le (by simp)) hLip1
      (fun z hz => nativeExteriorFlux_zero_on_cube K hK.le J1 z hz)
  have hDGW : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),∀ j k,
      wkpCoordinateCLM (singleDerivIndex (m+1) k) (G j).val x=
        fderiv ℝ (nativeExteriorFlux A J1)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (wkpGradientCLM (partialDerivCLM k W) x) j := by
    simpa only [hW] using hDG
  obtain ⟨hMem,hSobEstimate⟩ := hSob T hT hSlope p ε L A r τ hp hε hL hA hr hτ W G hDGW hEnergy
  have hSize : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      (∑ i : Fin (m+1),(baseRepresentative (G i).val x)^2)=exteriorWeightedPowerSize p ε L A r τ W x := by
    filter_upwards [hG] with x hx
    let a := wkpGradientCLM U x
    calc
      (∑ i : Fin (m+1),(baseRepresentative (G i).val x)^2)=‖nativeExteriorFlux A J1 a‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl (fun i hi => congrArg (fun z : ℝ => z^2) (hx i))
      _ = (nativeExteriorGate A a)^2*‖J1 a‖^2 := by
        simp only [nativeExteriorFlux,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      _ = _ := by
        rw [cappedWeightedPowerMap_norm_sq p ε L r τ hε hL hτ a]
        simp only [exteriorWeightedPowerSize,cappedWeightedPowerSize,cappedConstitutiveWeight,cappedGradientTestWeight,hW]
        rfl
  have hGC : 0 ≤ C^2*(2*(cappedPowerFactor p r)^2+4*T*(A+1)) := by positivity
  refine ⟨G,hG,hSize,hMem,cappedWeightedPowerSize_integrable D.carrier.isOpen D.bounded p ε L r τ hp hε hL hr hτ W,?_⟩
  have h1 := mul_le_mul_of_nonneg_left hSobEstimate (sq_nonneg (min 1 (p-1)))
  have h2 := mul_le_mul_of_nonneg_left hEnergyEstimate hGC
  calc
    (min 1 (p-1))^2*(∑ i : Fin (m+1),((eLpNorm (baseCoordCLM (G i)) q
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))).toReal)^2) ≤
        (min 1 (p-1))^2*(C^2*(2*(cappedPowerFactor p r)^2+4*T*(A+1))*
          (∫ x,exteriorRelativeQuadraticEnergy p ε L A r τ W x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) := h1
    _ = C^2*(2*(cappedPowerFactor p r)^2+4*T*(A+1))*((min 1 (p-1))^2*
          (∫ x,exteriorRelativeQuadraticEnergy p ε L A r τ W x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) := by ring
    _ ≤ _ := h2.trans_eq (by dsimp only [A];ring)

end WeightedCalderon.Extension
