module
public import SobolevFluxPointwise
/-! D139 pre-divergence VECTOR estimate on the genuine rough Sobolev graphs.
This exposes the vector calculation before normalized divergence in
UniformSobolevNonlinearity, with that checked project's attribution retained.
The same constructed power reaction and coefficient graph are kept. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n k : ℕ} [NeZero n]

theorem actual_sobolevRemainderFlux_zero
    (hk : (n:ℝ)<2*((k+1:ℕ):ℝ)) (p : ℝ) (axis : Fin n)
    (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0=0)
    (B : FluxCoefficientGraphs n k) :
    sobolevRemainderFlux hk p axis f hf hf0 B 0=0 := by
  simp only [sobolevRemainderFlux,map_zero,sobolevFluxRemainderComponent_zero]
  change scalarFamilyMultiplierCLM B.w
    (matrixSobolevCLM B.J (0 : Fin n→WholeHk n (k+1)))=0
  simp only [map_zero]

theorem exists_uniform_sobolevRemainderFlux_estimate
    (hk : (n:ℝ)<2*((k+1:ℕ):ℝ)) (p D : ℝ) (hD : 0≤D) :
    ∃ f : ℝ→ℝ,∃ hf : ContDiff ℝ ∞ f,∃ hf0 : f 0=0,
      ∃ deltaPower Cflux delta : ℝ,0<deltaPower ∧ 0≤Cflux ∧
        0<delta ∧ delta≤1 ∧
        (∀ W : WholeHk n (k+1),‖W‖≤deltaPower →
          baseRepresentative (scalarSobolevReaction hk f hf hf0 W)=ᵐ[volume]
            (fun x => (1+baseRepresentative W x)^((p-2)/2)-1)) ∧
        ∀ (axis : Fin n) (B : FluxCoefficientGraphs n k),B.normBound D →
          (∀ U : WholeHk n (k+2),‖U‖≤delta →
            ‖sobolevSquareIncrement hk B.q B.g (transformedJetCLM axis B.J U)‖≤deltaPower) ∧
          ∀ rho : ℝ,0≤rho → rho≤delta →
            ∀ U V : WholeHk n (k+2),‖U‖≤rho → ‖V‖≤rho →
              ‖sobolevRemainderFlux hk p axis f hf hf0 B U-
                sobolevRemainderFlux hk p axis f hf hf0 B V‖ ≤ Cflux*rho*‖U-V‖ := by
  obtain ⟨f,hf,hf0,dp,Cf,df,hdp,_hdp1,hCf,hdf,_hdf1,hAgree,hFlux⟩ :=
    exists_uniform_powerFlux_sobolev_estimate (m:=n) hk ((p-2)/2) D hD
  let C1 := wkTopMultiplierNormBound n (k+1)*D
  have hC1 : 0≤C1 := mul_nonneg (wkTopMultiplierNormBound_nonneg _ _) hD
  let L := 1+2*(n:ℝ)*C1
  have hL : 0<L := by dsimp [L]; positivity
  have hL0 : 0≤L := hL.le
  have hCap : 2*(n:ℝ)*C1≤L := by dsimp [L]; linarith
  let CF := C1*((n:ℝ)*C1)*Cf*L^2
  have hCF : 0≤CF := by dsimp [CF]; positivity
  let delta := min 1 (df/(L+1))
  have hd : 0<delta := lt_min zero_lt_one (div_pos hdf (by linarith))
  have hd1 : delta≤1 := min_le_left _ _
  have hLdelta : L*delta≤df := by
    have hh : delta*(L+1)≤df :=
      (le_div_iff₀ (show 0<L+1 by linarith)).mp (min_le_right _ _)
    nlinarith
  refine ⟨f,hf,hf0,dp,CF,delta,hdp,hCF,hd,hd1,hAgree,?_⟩
  intro axis B hB
  rcases hB with ⟨hJ,hq,hg,ha,hw,_hb⟩
  obtain ⟨hTsmall,hRlip⟩ := hFlux B.q B.g B.a hq hg ha
  have hZnorm (U : WholeHk n (k+2)) :
      ‖transformedJetCLM axis B.J U‖≤L*‖U‖ :=
    (transformedJetCLM_norm_le axis B.J D hD hJ U).trans
      (mul_le_mul_of_nonneg_right hCap (norm_nonneg U))
  constructor
  · intro U hU
    exact hTsmall _ ((hZnorm U).trans
      ((mul_le_mul_of_nonneg_left hU hL0).trans hLdelta))
  · intro rho hrho hrhod U V hU hV
    let ZU := transformedJetCLM axis B.J U
    let ZV := transformedJetCLM axis B.J V
    let RU : Fin n→WholeHk n (k+1) := fun i =>
      sobolevFluxRemainderComponent hk f hf hf0 ((p-2)/2) B.q B.g B.a ZU i
    let RV : Fin n→WholeHk n (k+1) := fun i =>
      sobolevFluxRemainderComponent hk f hf hf0 ((p-2)/2) B.q B.g B.a ZV i
    have hrho' : L*rho≤df :=
      (mul_le_mul_of_nonneg_left hrhod hL0).trans hLdelta
    have hZU : ‖ZU‖≤L*rho := (hZnorm U).trans (mul_le_mul_of_nonneg_left hU hL0)
    have hZV : ‖ZV‖≤L*rho := (hZnorm V).trans (mul_le_mul_of_nonneg_left hV hL0)
    have hZd : ‖ZU-ZV‖≤L*‖U-V‖ := by
      change ‖transformedJetCLM axis B.J U-transformedJetCLM axis B.J V‖≤_
      rw [←map_sub]
      exact hZnorm _
    have hRd : ‖RU-RV‖≤Cf*L^2*rho*‖U-V‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      exact ((hRlip (L*rho) (mul_nonneg hL0 hrho) hrho' ZU ZV hZU hZV i).trans
        (mul_le_mul_of_nonneg_left hZd (mul_nonneg hCf (mul_nonneg hL0 hrho)))).trans_eq
          (by ring)
    have hWeight :
        scalarFamilyMultiplierCLM B.w (matrixSobolevCLM B.J RU)-
          scalarFamilyMultiplierCLM B.w (matrixSobolevCLM B.J RV)=
        scalarFamilyMultiplierCLM B.w (matrixSobolevCLM B.J (RU-RV)) := by
      simp only [map_sub]
    change ‖scalarFamilyMultiplierCLM B.w (matrixSobolevCLM B.J RU)-
      scalarFamilyMultiplierCLM B.w (matrixSobolevCLM B.J RV)‖≤_
    rw [hWeight]
    calc
      _ ≤ C1*‖matrixSobolevCLM B.J (RU-RV)‖ :=
        norm_scalarFamilyMultiplierCLM_apply_le B.w D hD hw _
      _ ≤ C1*(((n:ℝ)*C1)*‖RU-RV‖) :=
        mul_le_mul_of_nonneg_left (norm_matrixSobolevCLM_apply_le B.J D hD hJ _) hC1
      _ ≤ C1*(((n:ℝ)*C1)*(Cf*L^2*rho*‖U-V‖)) := by gcongr
      _ = CF*rho*‖U-V‖ := by dsimp [CF]; ring

end WeightedCalderon.Nonlinear
end
