module
public import FirstLogSourceActualBoundaryPatchHolder
public import ClosedHalfballHolderScalarJet
public import ActualGradientHolderDual

/-! First-log uniform adaptation by Codex AI: constants before EVERY coefficient, physical-domain J0/J1 only. Attributed original proof. The original weighted capped weak PDE constructs an ACTUAL closed-boundary
scalar jet with the same Holder exponent, not merely an abstract vector-field
extension. Real zero-trace limits construct the scalar, true open PDE
derivatives construct its Holder limiting jet, and Mathlib's convex-open
derivative-limit theorem proves the true relative scalar derivative.
The fixed smaller patch is chosen BEFORE every regularization and solution.
The actual given atlas, core, and all-face orthogonality remain explicit;
normal-chart atlas integration, uncapped limits and family uniformity are
separate. Codex AI; reused proofs are attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_actual_closed_boundary_scalar_jet
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (aChart : Fin A0.N)
    (hE : ContDiff ℝ ∞ (fun x => A0.chart aChart x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart aChart).symm y))
    (p θpde : ℝ) (hp : 1<p) (hθpde : 0<θpde) (hθpde1 : θpde≤1)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (hf0 : ContDiff ℝ ∞ f0)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0≤E0)
    {q : ENNReal} (hq2 : 2<q) (hqtop : q≠⊤)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θpde<k0) (hkk : k0<k1) (hk1 : k1<1)
    (ξ η χ θcut : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun⊆(A0.chart aChart).target)
    (hξbound : ∀ y∈HalfSpace.upper (m+1),|ξ.toFun y|≤1)
    (Kdatum V : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hKdatum : IsCompact Kdatum) (hKt : Kdatum⊆(A0.chart aChart).target)
    (hV : IsOpen V) (hKV : Kdatum⊆V) (hχK : tsupport χ.toFun⊆Kdatum)
    (hξcore : ∀ y∈Kdatum,ξ.toFun=ᶠ[nhds y] 1)
    (hηcore : ∀ y∈Kdatum,η.toFun=ᶠ[nhds y] 1)
    (hθcore : EqOn θcut.toFun (fun _ => 1) V)
    (z0 : EuclideanSpace ℝ (Fin m))
    (hP0K : joinTangentialNormal (z0,0) ∈ interior Kdatum)
    (hχP0 : χ.toFun =ᶠ[nhds (joinTangentialNormal (z0,0))] 1)
    (hOrth : ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kdatum →
      ∀ i : Fin (m+1),i ≠ Fin.last m →
        ⟪chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
          chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0))
            (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ = 0)
    :
    ∃ (r : ℝ) (aHolder Cholder : ℝ≥0),
      0 < r ∧ 0 < aHolder ∧ aHolder < 1 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure (m+1) Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure (m+1) Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∃ (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        (Gc : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1))),
        ContDiffOn ℝ 1 v Ω ∧ ContinuousOn Gc Ω ∧
        v =ᵐ[domainMeasure (m+1) Ω] wkpBaseCoordinateCLM U ∧
        Gc =ᵐ[domainMeasure (m+1) Ω] wkpGradientCLM U ∧
        (∀ x ∈ Ω,HasFDerivAt v (innerSL ℝ (Gc x)) x) ∧
        let vc := fun y => v ((A0.chart aChart).symm y)
        ∃ (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          (J : EuclideanSpace ℝ (Fin (m+1)) →
            EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ),
          EqOn u vc (ball (joinTangentialNormal (z0,0)) r ∩ HalfSpace.upper (m+1)) ∧
          EqOn u (fun y => f0 ((A0.chart aChart).symm y))
            (ball (joinTangentialNormal (z0,0)) r ∩ {y | y (Fin.last m) = 0}) ∧
          ContinuousOn u
            (ball (joinTangentialNormal (z0,0)) r ∩ {y | 0 ≤ y (Fin.last m)}) ∧
          ContinuousOn J
            (ball (joinTangentialNormal (z0,0)) r ∩ {y | 0 ≤ y (Fin.last m)}) ∧
          HolderOnWith Cholder aHolder J
            (ball (joinTangentialNormal (z0,0)) r ∩ {y | 0 ≤ y (Fin.last m)}) ∧
          EqOn J (fderiv ℝ vc)
            (ball (joinTangentialNormal (z0,0)) r ∩ HalfSpace.upper (m+1)) ∧
          ∀ y ∈ ball (joinTangentialNormal (z0,0)) r ∩ {y | 0 ≤ y (Fin.last m)},
            HasFDerivWithinAt u (J y) {x | 0 ≤ x (Fin.last m)} y := by
  classical
  obtain ⟨R,cPatch,aHolder,Cholder,hR,hRquarter,
      hcPatch,hcPatchQuarter,haHolder,haHolder1,hPDE⟩ :=
    exists_first_log_uniform_source_actual_boundary_patch_holder_and_trace
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 f0 J0 J1 hJ1
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore z0 hP0K hχP0 hOrth
  let P0 := joinTangentialNormal (z0,0)
  obtain ⟨δ,hδ,hδK⟩ :=
    Metric.eventually_nhds_iff.mp ((mem_interior_iff_mem_nhds).mp hP0K)
  let rOpen := min (cPatch*R) (δ/2)
  have hrOpen : 0 < rOpen := lt_min (mul_pos hcPatch hR) (by positivity)
  have hrPatch : rOpen ≤ cPatch*R := min_le_left _ _
  have hrDelta : rOpen ≤ δ/2 := min_le_right _ _
  have hBallK : ball P0 rOpen ⊆ Kdatum := by
    intro y hy
    apply hδK
    have hd : dist y P0 < rOpen := hy
    linarith only [hd,hrDelta,hδ]
  have hSubPatch : ball P0 rOpen ∩ HalfSpace.upper (m+1) ⊆
      ball P0 (cPatch*R) ∩ HalfSpace.upper (m+1) := by
    intro y hy
    exact ⟨ball_subset_ball hrPatch hy.1,hy.2⟩
  refine ⟨rOpen/2,aHolder,Cholder,by positivity,haHolder,haHolder1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨v,Gc,hv,hGc,hva,hGa,hDv,hGradientHolder,hTrace⟩ :=
    hPDE b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  let vc := fun y => v ((A0.chart aChart).symm y)
  have hMap : MapsTo (fun y => (A0.chart aChart).symm y)
      (ball P0 rOpen ∩ HalfSpace.upper (m+1)) Ω := by
    intro y hy
    have hyT := hKt (hBallK hy.1)
    apply ((A0.chart_mem_iff_upper aChart) _ ((A0.chart aChart).map_target hyT)).mpr
    simpa only [(A0.chart aChart).right_inv hyT] using hy.2
  have hvc : ContDiffOn ℝ 1 vc (ball P0 rOpen ∩ HalfSpace.upper (m+1)) :=
    hv.comp (hEi.of_le (by simp)).contDiffOn hMap
  have hTraceEvery : ∀ x ∈ ball P0 rOpen,x (Fin.last m) = 0 →
      Tendsto vc (nhdsWithin x (HalfSpace.upper (m+1)))
        (nhds (f0 ((A0.chart aChart).symm x))) := by
    intro x hx hx0
    let z := (splitTangentialNormal x).1
    have hxEq : joinTangentialNormal (z,0) = x := by
      calc
        joinTangentialNormal (z,0) = joinTangentialNormal (splitTangentialNormal x) := by
          apply congrArg joinTangentialNormal
          refine Prod.ext ?_ ?_
          · rfl
          · change 0 = x (Fin.last m)
            exact hx0.symm
        _ = x := join_splitTangentialNormal x
    rw [←hxEq]
    apply hTrace z
    rw [hxEq]
    exact ball_subset_ball hrPatch hx
  obtain ⟨u,J,huVC,huF,huCont,hJCont,hJHolder,hJEq,hJet⟩ :=
    exists_actual_closed_halfball_holder_scalar_jet vc
      (fun y => f0 ((A0.chart aChart).symm y))
      (hf0.continuous.comp hEi.continuous) P0 rOpen hrOpen Cholder aHolder haHolder
      (hvc.differentiableOn (by norm_num))
      (actual_holderOn_fderiv_of_holder_gradient vc _ Cholder aHolder
        (hGradientHolder.mono hSubPatch)) hTraceEvery
  exact ⟨v,Gc,hv,hGc,hva,hGa,hDv,u,J,huVC,huF,huCont,hJCont,hJHolder,hJEq,hJet⟩

end WeightedCalderon.CriticalRegularity
