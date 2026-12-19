module
public import FirstLogSourceUniformCappedFrontierScalarFamily
public import FirstLogCappedChartHolderRepresentativeTransfer
public import UniformClosedDomainScalarAssembly
public import CappedWeakMaximum

/-! SOURCE-ONLY common first-log capped family on the ENTIRE closed domain.
All scalar/gradient representatives, genuine weak states, maximum bounds,
normal geometry and finite scalar partitions are constructed. The index below
records ONLY the coefficient/caps and their real first-jet bounds. The same
positive Holder exponent and actual derivative/value budgets precede ALL logs,
regularizations and solutions. Codex AI; attributed
actual first-log DG, weak maximum and supported finite scalar proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private structure FirstLogCappedParameter (m : ℕ)
    (Ω : Set (Space (m+1))) (J0 J1 : ℝ) where
  b : Space (m+1) → ℝ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  zero : ∀ x∈Ω,|b x| ≤ J0
  first : ∀ x∈Ω,‖gradient b x‖ ≤ J1
  eps : ℝ
  upper : ℝ
  eps_pos : 0 < eps
  eps_one : eps ≤ 1
  upper_one : 1 ≤ upper

theorem exists_first_log_uniform_source_capped_closed_domain_scalar_family
    {m : ℕ} [Fact (0  <  m+1)] (D : SmoothBoundedDomain (m+1)) (hn : 2  ≤  m+1)
    (p : ℝ) (hp : 1 < p) (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (J0 J1 : ℝ) (hJ0 : 0 ≤ J0) (hJ1 : 0 ≤ J1) :
    ∃ (H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
      (E N : ℝ) (a A B M : ℝ≥0),
      0 ≤ E ∧ 0 < N ∧
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f0 ∧
      (wkpGradientCLM H : Space (m+1) → Space (m+1))
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] gradient f0 ∧
      0 < a ∧ a < 1 ∧
      ∀ b : Space (m+1) → ℝ,ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x∈D.carrier,|b x| ≤ J0) → (∀ x∈D.carrier,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∃ (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
        (v : Space (m+1) → ℝ) (Gc : Space (m+1) → Space (m+1))
        (F : Space (m+1) → ℝ),
        U-H∈wkp0SubmoduleOn ∧
        (∀ w : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
          Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) ∧
        Integrable (nativeCappedRelativeSize p ε L U)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ x,nativeCappedRelativeSize p ε L U x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ≤ E ∧
        (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
          ‖wkpGradientCLM U x‖ ≤ N) ∧
        ContDiffOn ℝ 1 v D.carrier ∧ ContinuousOn Gc D.carrier ∧
        v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] wkpBaseCoordinateCLM U ∧
        Gc =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] wkpGradientCLM U ∧
        (∀ x∈D.carrier,HasFDerivAt v (innerSL ℝ (Gc x)) x) ∧
        (∀ x∈D.carrier,‖Gc x‖ ≤ N) ∧
        ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ HolderWith A a (fderiv ℝ F) ∧
        (∀ x,‖fderiv ℝ F x‖ ≤ B) ∧
        (∀ x∈closure (D.carrier : Set (Space (m+1))),‖F x‖ ≤ M) ∧
        EqOn F v D.carrier ∧ EqOn F f0 (frontier (D.carrier : Set (Space (m+1)))) := by
  classical
  obtain ⟨H,E,N,V,a0,A0,B0,hE,hN,hHBase,hHGrad,hV,hFrontier,ha0,ha01,hFamily⟩ :=
    exists_first_log_uniform_source_capped_whole_frontier_scalar_family
      D hn p hp f0 hf0 J0 J1 hJ0 hJ1
  let Ω : Set (Space (m+1)) := D.carrier
  let T := FirstLogCappedParameter m Ω J0 J1
  have hStates (i : T) := hFamily i.b i.smooth i.compact i.zero i.first
    i.eps i.upper i.eps_pos i.eps_one i.upper_one
  choose U v Gc F hTrace hWeak hInt hEnergy hCap hv hGc hva hGa hDv hGcCap
    hFC hFc hFH hFB hFv hF0 using hStates
  obtain ⟨M0,hM01,hMaximum⟩ :=
    exists_uniform_actual_capped_weak_value_bound D f0 hf0.continuous.continuousOn
  have hM0 : 0 ≤ M0 := zero_le_one.trans hM01
  let M : ℝ≥0 := ⟨M0,hM0⟩
  let Ng : ℝ≥0 := ⟨N,hN.le⟩
  have hValue (i : T) : ∀ x∈Ω,‖v i x‖ ≤ M0 := by
    have hBound := hMaximum p i.eps i.upper hp i.eps_pos
      (zero_lt_one.trans_le i.upper_one) i.b (i.smooth.of_le (by simp))
      (U i) H hHBase (hTrace i) (hWeak i)
    have hAE : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,x∈Ω → ‖v i x-0‖ ≤ M0 := by
      filter_upwards [hva i,hBound] with x hx hb hxΩ
      simpa only [hx,sub_zero,Real.norm_eq_abs] using hb
    simpa only [sub_zero] using continuousOn_open_norm_bound_of_ae
      Ω Ω D.carrier.isOpen subset_rfl (v i) (hv i).continuousOn 0 M0 hAE
  obtain ⟨q,hq2,hq⟩ := exists_gradient_moser_sobolev_exponent (m+1) (by omega)
  have hInterior : ∀ P∈Ω,∃ (r : ℝ) (C b Mi Ni : ℝ≥0),
      0 < r ∧ closedBall P r⊆Ω ∧ 0 < b ∧ b < 1 ∧
      ∀ i : T,ContDiffOn ℝ 1 (v i) (ball P r) ∧
        HolderOnWith C b (fderiv ℝ (v i)) (ball P r) ∧
        ‖v i P‖ ≤ Mi ∧ ‖fderiv ℝ (v i) P‖ ≤ Ni := by
    intro P hP
    obtain ⟨s,hs,hBall⟩ := Metric.isOpen_iff.mp D.carrier.isOpen P hP
    have hClosedS : closedBall P (s/2)⊆Ω := by
      intro x hx
      apply hBall
      have hd : dist x P ≤ s/2 := hx
      change dist x P < s
      linarith only [hd,hs]
    obtain ⟨r0,η,Ci,ai,hr0,hr01,hη,hη1,hCi,hai,hai1,hTransfer⟩ :=
      exists_first_log_uniform_capped_chart_holder_for_every_true_C1_representative
        D.carrier.isOpen D.bounded D.nonempty (fun x : Space (m+1) => x)
        contDiff_id {P} isCompact_singleton p (1/4) hp (by norm_num) (by norm_num)
        J0 J1 hJ1 N hN.le E hE hq2 hq
        (k0 := 1/2) (k1 := 3/4) (by norm_num) (by norm_num) (by norm_num)
    let R : ℝ := min (s/2) r0
    have hR : 0 < R := lt_min (by positivity) hr0
    have hRR0 : R ≤ r0 := min_le_right _ _
    have hClosedR : closedBall P R⊆Ω :=
      (closedBall_subset_closedBall (min_le_left _ _)).trans hClosedS
    let r : ℝ := η*R/2
    have hr : 0 < r := by dsimp only [r];positivity
    have hηR : η*R ≤ R := mul_le_of_le_one_left hR.le hη1
    have hrR : r ≤ R := by dsimp only [r];linarith only [hηR,hR]
    have hClosedr : closedBall P r⊆Ω :=
      (closedBall_subset_closedBall hrR).trans hClosedR
    let C : ℝ≥0 := Real.toNNReal ((Ci : ℝ)*(N+1)/R^(ai : ℝ))
    refine ⟨r,C,ai,M,Ng,hr,hClosedr,hai,hai1,?_⟩
    intro i
    have hBallΩ : ball P R⊆Ω := ball_subset_closedBall.trans hClosedR
    have hLocal : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (ball P R),‖wkpGradientCLM (U i) x‖ ≤ N+1 :=
      ((hCap i).filter_mono (ae_mono (domainMeasure_le hBallΩ))).mono
        (fun x hx => hx.trans (by linarith))
    have hSub : ball P r⊆ball P (η*R) :=
      ball_subset_ball (by dsimp only [r];nlinarith only [mul_pos hη hR])
    have hMap : MapsTo (fun x : Space (m+1) => x) (ball P r) Ω :=
      fun x hx => hClosedr (ball_subset_closedBall hx)
    have hH := hTransfer i.b i.smooth i.compact i.zero i.first
      i.eps i.upper i.eps_pos i.eps_one i.upper_one (U i) (hWeak i)
      (hEnergy i) (hCap i) (v i) (hv i) (hva i) P R (by simp)
      hR hRR0 hClosedR (N+1) (by positivity) hLocal
      (ball P r) isOpen_ball hSub hMap
    refine ⟨(hv i).mono (ball_subset_closedBall.trans hClosedr),?_,hValue i P hP,?_⟩
    · simpa only [Function.comp_def] using hH
    · rw [(hDv i P hP).fderiv,innerSL_apply_norm]
      exact hGcCap i P hP
  obtain ⟨a,A,B,ha,ha1,hAssembly⟩ :=
    exists_uniform_actual_whole_closed_domain_scalar_C1_holder_extension
      Ω D.carrier.isOpen D.bounded v F f0 V hV hFrontier a0 A0 B0 ha0 ha01
      hFC hFH hFB hFv hF0 hInterior
  refine ⟨H,E,N,a,A,B,M,hE,hN,hHBase,hHGrad,ha,ha1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL
  let i : T := ⟨b,hb,hbc,hb0,hb1,ε,L,hε,hε1,hL⟩
  obtain ⟨g,hg,hgc,hgH,hgD,hgv,hg0⟩ := hAssembly i
  have hClosedValue : ∀ x∈closure Ω,‖g x‖ ≤ M := by
    have hCl : closure Ω⊆{x | ‖g x‖ ≤ M0} :=
      closure_minimal (fun x hx => by change ‖g x‖ ≤ M0;rw [hgv hx];exact hValue i x hx)
        (isClosed_le hg.continuous.norm continuous_const)
    exact fun x hx => hCl hx
  exact ⟨U i,v i,Gc i,g,hTrace i,hWeak i,hInt i,hEnergy i,hCap i,
    hv i,hGc i,hva i,hGa i,hDv i,hGcCap i,hg,hgc,hgH,hgD,hClosedValue,hgv,hg0⟩

end WeightedCalderon.CriticalRegularity
