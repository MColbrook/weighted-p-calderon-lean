module
public import FirstLogSourceUniformCappedClosedDomainScalarFamily
public import UniformCompactC1ScalarSubsequence
public import WeakAffineJointGraphLimit
public import GlobalCappedGradientCompactness
public import CappedOriginalWeakGraphLimit
public import GlobalCappedFluxEquation
public import Mathlib.Topology.Connected.Clopen

/-! FIRST-log uniform original limit on ENTIRE closed domain: common constants BEFORE every coefficient, paired actual scalar/derivative limit and SAME native graph. Attributed original proof, Codex AI. Genuine original uncapped minimum-exponent scalar graph and ONE actual
compact ambient C1/Holder scalar near the ENTIRE frontier. The SAME source-only
capped family supplies true gradients, values, trace, energy and boundary scalar
extensions. A global AE gradient subsequence is refined by the genuine PAIRED
scalar/actual-derivative compactness theorem. ONE native weak ultrafilter then
identifies both the actual original gradient and the actual scalar collar.
The literal original flux equation is derived by the existing actual DCT proof.
No convergence, scalar identification, gradient cap, atlas, boundary modulus or
ambient scalar-extension certificate is supplied. Original-p trace upgrade,
transport to every original solution and entire closed-domain assembly follow
separately. Codex AI; source variational/Moser, original compactness/weak graph,
PDEAtlas and Mathlib proofs reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_original_closed_domain_scalar_minimum_graph_limit
    {m : ℕ} [Fact (0 < m+1)] (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (p : ℝ) (hp : 1 < p)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (J0 J1 : ℝ) (hJ0 : 0≤J0) (hJ1 : 0≤J1)
    (ε L : ℕ → ℝ) (hε : ∀ j,0 < ε j) (hε1 : ∀ j,ε j ≤ 1)
    (hL : ∀ j,1 ≤ L j) (hεlim : Tendsto ε atTop (𝓝 0))
    (hLlim : Tendsto L atTop atTop) :
    ∃ (E N : ℝ) (a A B : ℝ≥0),
      0≤E ∧ 0<N ∧ 0<a ∧ a<1 ∧
      ∀ b : Space (m+1) → ℝ,ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x∈D.carrier,|b x|≤J0) → (∀ x∈D.carrier,‖gradient b x‖≤J1) →
      ∃ (Q W : WkpSpaceOn (m+1) 1 (cappedMinimumExponent p)
        (D.carrier : Set (Space (m+1)))) (g : Space (m+1) → ℝ),
      (wkpBaseCoordinateCLM Q : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] f0 ∧
      (wkpGradientCLM Q : Space (m+1) → Space (m+1))
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] gradient f0 ∧
      W-Q ∈ wkp0SubmoduleOn ∧
      MemLp (fun x => wkpGradientCLM W x) (ENNReal.ofReal p)
        (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
      Integrable (fun x => ‖wkpGradientCLM W x‖^p)
        (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
      (∫ x,‖wkpGradientCLM W x‖^p ∂SobolevSpace.domainMeasure (m+1) D.carrier) ≤ E ∧
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,‖wkpGradientCLM W x‖ ≤ N) ∧
      ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      HolderWith A a (fderiv ℝ g) ∧ (∀ x,‖fderiv ℝ g x‖ ≤ B) ∧
      (wkpBaseCoordinateCLM W : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] g ∧
      (gradient g =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] wkpGradientCLM W) ∧
      EqOn g f0 (frontier (D.carrier : Set (Space (m+1)))) ∧
      (∀ ψ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))),
        Integrable (fun x =>
          ⟪(Real.exp (b x)*‖wkpGradientCLM W x‖^(p-2)) • wkpGradientCLM W x,
            gradient ψ.1.toFun x⟫_ℝ) (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
        (∫ x,⟪(Real.exp (b x)*‖wkpGradientCLM W x‖^(p-2)) • wkpGradientCLM W x,
          gradient ψ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) D.carrier) = 0) := by
  classical
  let Ω : Set (Space (m+1)) := D.carrier
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) Ω) := ⟨by
    simpa only [SobolevSpace.domainMeasure,Measure.restrict_apply_univ] using
      D.bounded.measure_lt_top (μ := volume)⟩
  obtain ⟨H,E,N,a,A,B,M,hE,hN,hHBase,hHGrad,ha,ha1,hFamily⟩ :=
    exists_first_log_uniform_source_capped_closed_domain_scalar_family
      D hn p hp f0 hf0 J0 J1 hJ0 hJ1
  have hΩProper : Ω ≠ univ := by
    intro he
    exact NormedSpace.unbounded_univ ℝ (Space (m+1)) (he ▸ D.bounded)
  obtain ⟨P,hP⟩ := (nonempty_frontier_iff.mpr ⟨D.nonempty,hΩProper⟩)
  obtain ⟨r,hr,hClosure⟩ := D.bounded.closure.subset_closedBall_lt 0 P
  let R := 2*(r+1)
  have hR : 0 < R := by dsimp [R]; linarith only [hr]
  have hCore : closure Ω ⊆ closedBall P (R/2) := by
    intro x hx
    have hd := hClosure hx
    change dist x P ≤ R/2
    have hdx : dist x P ≤ r := hd
    dsimp [R]
    linarith only [hdx]
  let M0 : ℝ≥0 := ⟨‖f0 P‖,norm_nonneg _⟩
  obtain ⟨Aout,Bout,hCompact⟩ :=
    exists_uniform_actual_compact_C1_holder_scalar_subsequence
      P R hR M0 B A a ha ha1.le
  refine ⟨E,N,a,Aout,Bout,hE,hN,ha,ha1,?_⟩
  intro b hb hbc hb0 hb1
  have hex j := hFamily b hb hbc hb0 hb1 (ε j) (L j) (hε j) (hε1 j) (hL j)
  choose U v G F hTrace hWeak hInt hEnergy hCap hv hG hva hGa hDv hGCap
    hFC hFc hFH hFB hFValue hFv hF0 using hex
  obtain ⟨a0,φ,hφ,ha0,hMem,hInt0,hI0,hGradLimit⟩ :=
    exists_global_capped_gradient_ae_subsequence_with_original_energy
      (by omega : 0 < m+1) D.carrier.isOpen D.bounded D.nonempty
      p hp b hb hbc ε L hε hε1 hL hεlim hLlim U hWeak E hE hEnergy
  have hAnchor j : ‖F (φ j) P‖ ≤ M0 := by
    rw [hF0 (φ j) hP]
    exact le_rfl
  obtain ⟨ψ,g,hψ,hg,hgc,hgHolder,hgNorm,hValue,hJet⟩ :=
    hCompact (fun j => F (φ j)) (fun j => hFC (φ j)) hAnchor
      (fun j => hFB (φ j)) (fun j => hFH (φ j))
  let χ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψ
  let S : Set (Space (m+1)) := Ω
  have hS : IsOpen S := D.carrier.isOpen
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) S) := ⟨by
    simpa only [SobolevSpace.domainMeasure,Measure.restrict_apply_univ] using
      (D.bounded.subset subset_rfl).measure_lt_top (μ := volume)⟩
  have hBaseF j : (wkpBaseCoordinateCLM (U j) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) S] F j := by
    filter_upwards [(hva j).filter_mono (ae_mono (domainMeasure_le subset_rfl)),
      ae_restrict_mem hS.measurableSet] with x hx hxS
    exact hx.symm.trans ((hFv j hxS).symm)
  have hScalarLimit : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) S,
      Tendsto (fun j => wkpBaseCoordinateCLM (U (χ j)) x) atTop (𝓝 (g x)) := by
    filter_upwards [ae_all_iff.mpr hBaseF,ae_restrict_mem hS.measurableSet] with x hx hxS
    have hl := hValue.tendsto_at (hCore (subset_closure hxS))
    simpa only [χ,Function.comp_apply,fun j => hx (φ (ψ j))] using! hl
  have hGradientLimit : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,
      Tendsto (fun j => wkpGradientCLM (U (χ j)) x) atTop (𝓝 (a0 x)) := by
    filter_upwards [hGradLimit] with x hx
    exact hx.comp hψ.tendsto_atTop
  let J : WkpSpaceOn (m+1) 1 2 Ω →L[ℝ]
      WkpSpaceOn (m+1) 1 (cappedMinimumExponent p) Ω :=
    lowerExponentOfFiniteMeasureCLM (cappedMinimumExponent_ennreal_le_two p)
  let Q := J H
  let T := fun j => J (U (χ j))
  obtain ⟨D0,hD0,hBudget⟩ := exists_uniform_capped_minimum_graph_budget
    (by omega : 0 < m+1) D.bounded p hp H E hE
  have hTBound j : ‖T j‖ ≤ D0 :=
    hBudget (ε (χ j)) (hε (χ j)) (hε1 (χ j)) (L (χ j)) (hL (χ j))
      (U (χ j)) (hTrace (χ j)) (hEnergy (χ j))
  have hTTrace j : T j-Q ∈ wkp0SubmoduleOn := by
    have hh := lowerExponent_preserves_native_zeroTrace
      (cappedMinimumExponent_ennreal_le_two p)
      (⟨U (χ j)-H,hTrace (χ j)⟩ : Wkp0SpaceOn (m+1) 1 2 Ω)
    simpa only [map_sub] using! hh
  have hTBase j : (wkpBaseCoordinateCLM (T j) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) S] fun x => wkpBaseCoordinateCLM (U (χ j)) x :=
    (lowerExponentOfFiniteMeasure_apply_ae (cappedMinimumExponent_ennreal_le_two p)
      (U (χ j)) (baseIndex (m+1) 1)).filter_mono
        (ae_mono (domainMeasure_le subset_rfl))
  have hTScalar : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) S,
      Tendsto (fun j => wkpBaseCoordinateCLM (T j) x) atTop (𝓝 (g x)) := by
    filter_upwards [ae_all_iff.mpr hTBase,hScalarLimit] with x hx hl
    simpa only [hx] using! hl
  have hTGradient j : (wkpGradientCLM (T j) : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] fun x => wkpGradientCLM (U (χ j)) x :=
    SobolevSpace.GraphSpace.lowerExponent_gradient_ae (cappedMinimumExponent_ennreal_le_two p) (U (χ j))
  have hTGradLimit : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,
      Tendsto (fun j => wkpGradientCLM (T j) x) atTop (𝓝 (a0 x)) := by
    filter_upwards [ae_all_iff.mpr hTGradient,hGradientLimit] with x hx hl
    simpa only [hx] using! hl
  have hq : (1 : ENNReal) < cappedMinimumExponent p := by
    exact_mod_cast cappedMinimumExponent_gt_one p hp
  obtain ⟨W,hWTrace,hWBase,hWGrad⟩ :=
    exists_actual_affine_weak_graph_with_joint_scalar_gradient_limits
      hq ENNReal.coe_ne_top hS.measurableSet subset_rfl Q T
      hTTrace D0 hD0 hTBound g a0 hTScalar hTGradLimit
  have hWMem := MemLp.ae_eq hWGrad.symm hMem
  have hWEq : (fun x => ‖wkpGradientCLM W x‖^p)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] fun x => ‖a0 x‖^p := by
    filter_upwards [hWGrad] with x hx
    rw [hx]
  have hWCap : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,‖wkpGradientCLM W x‖ ≤ N := by
    filter_upwards [hWGrad,hGradLimit,ae_all_iff.mpr hCap] with x hx hl hbnd
    rw [hx]
    exact le_of_tendsto hl.norm (Eventually.of_forall (fun j => hbnd (φ j)))
  have hWGradLimit : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,
      Tendsto (fun j => wkpGradientCLM (U (χ j)) x) atTop
        (𝓝 (wkpGradientCLM W x)) := by
    filter_upwards [hWGrad,hGradientLimit] with x hx hl
    simpa only [hx] using! hl
  have hQBase := (lowerExponentOfFiniteMeasure_apply_ae
    (cappedMinimumExponent_ennreal_le_two p) H (baseIndex (m+1) 1)).trans hHBase
  have hQGrad := (SobolevSpace.GraphSpace.lowerExponent_gradient_ae
    (cappedMinimumExponent_ennreal_le_two p) H).trans hHGrad
  have hBoundary : EqOn g f0 (frontier Ω) := by
    intro x hx
    have hl := hValue.tendsto_at (hCore (frontier_subset_closure hx))
    have hConst : Tendsto (fun j => F (φ (ψ j)) x) atTop (𝓝 (f0 x)) := by
      simpa only [fun j => hF0 (φ (ψ j)) hx] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => f0 x) atTop (𝓝 (f0 x)))
    exact tendsto_nhds_unique hl hConst
  have hFluxB := global_capped_gradient_limit_original_flux_equation
    (by omega : 0 < m+1) D.carrier.isOpen D.bounded D.nonempty p hp b hb hbc
    (ε ∘ χ) (L ∘ χ) (fun j => hε (χ j)) (fun j => hε1 (χ j)) (fun j => hL (χ j))
    (hεlim.comp hχ.tendsto_atTop) (hLlim.comp hχ.tendsto_atTop)
    (fun j => U (χ j)) (fun j => hWeak (χ j)) E hE
    (fun j => hEnergy (χ j)) (fun x => wkpGradientCLM W x)
    (Lp.memLp (wkpGradientCLM W)).aestronglyMeasurable hWGradLimit
  have hFGradient (j : ℕ) :
      gradient (F j) =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] wkpGradientCLM (U j) := by
    filter_upwards [hGa j,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxΩ
    have hGerm : F j =ᶠ[𝓝 x] v j := by
      filter_upwards [D.carrier.isOpen.mem_nhds hxΩ] with y hy
      exact hFv j hy
    have hGrad : gradient (F j) x=G j x := by
      apply (InnerProductSpace.toDual ℝ (Space (m+1))).injective
      rw [toDual_gradient,hGerm.fderiv_eq,(hDv j x hxΩ).fderiv]
      rfl
    exact hGrad.trans hx
  have hActualGrad :
      gradient g =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] wkpGradientCLM W := by
    filter_upwards [ae_all_iff.mpr hFGradient,hWGradLimit,
      ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hl hxΩ
    have hClassical := ((InnerProductSpace.toDual ℝ (Space (m+1))).symm.continuous.tendsto
      (fderiv ℝ g x)).comp (hJet.tendsto_at (hCore (subset_closure hxΩ)))
    have hClassical' : Tendsto (fun j => gradient (F (χ j)) x) atTop (𝓝 (gradient g x)) := by
      simpa only [gradient,χ,Function.comp_def] using hClassical
    have hRead : (fun j => gradient (F (χ j)) x)=
        (fun j => wkpGradientCLM (U (χ j)) x) := funext (fun j => hx (χ j))
    rw [hRead] at hClassical'
    exact tendsto_nhds_unique hClassical' hl
  refine ⟨Q,W,g,hQBase,hQGrad,hWTrace,hWMem,
    hInt0.congr hWEq.symm,(integral_congr_ae hWEq).trans_le hI0,
    hWCap,hg,hgc,hgHolder,hgNorm,hWBase,hActualGrad,hBoundary,?_⟩
  exact hFluxB

end WeightedCalderon.CriticalRegularity
