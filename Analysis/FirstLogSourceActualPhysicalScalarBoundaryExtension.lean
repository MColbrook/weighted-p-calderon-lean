module
public import FirstLogSourceActualAmbientChartScalarExtension
public import ChartPatchPhysicalGeometry
public import UniformActualSmoothScalarComposition

/-! First-log uniform adaptation by Codex AI: constants before EVERY coefficient, physical-domain J0/J1 only. Attributed original proof. The original weighted capped weak PDE constructs ONE actual ambient scalar
C1 function in the ORIGINAL PHYSICAL coordinates on a genuine boundary patch.
It agrees with the SAME true solution representative in the domain and with
the prescribed datum on the ACTUAL frontier. Its actual physical derivative
has a same-exponent Holder bound and uniform value/derivative norm bounds on
one fixed physical closed ball. All radii/budgets precede all states.
Every chart composition, source-room and frontier identity is proved.
Given smooth-total normal atlas/core conditions remain explicit; finite whole
boundary assembly, actual normal-atlas integration, uncapped limits and
coefficient-family uniformity are separate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_actual_physical_scalar_boundary_extension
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
    ∃ (δ : ℝ) (aHolder Cphys Mphys Nphys : ℝ≥0),
      0 < δ ∧ 0 < aHolder ∧ aHolder < 1 ∧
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
        ∃ F : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
          ContDiff ℝ 1 F ∧
          HolderOnWith Cphys aHolder (fderiv ℝ F)
            (closedBall ((A0.chart aChart).symm (joinTangentialNormal (z0,0))) δ) ∧
          (∀ x ∈ closedBall ((A0.chart aChart).symm (joinTangentialNormal (z0,0))) δ,
            ‖F x‖ ≤ Mphys) ∧
          (∀ x ∈ closedBall ((A0.chart aChart).symm (joinTangentialNormal (z0,0))) δ,
            ‖fderiv ℝ F x‖ ≤ Nphys) ∧
          EqOn F v
            (closedBall ((A0.chart aChart).symm (joinTangentialNormal (z0,0))) δ ∩ Ω) ∧
          EqOn F f0
            (closedBall ((A0.chart aChart).symm (joinTangentialNormal (z0,0))) δ ∩ frontier Ω) := by
  classical
  obtain ⟨r,aHolder,Aext,Njet,hr,haHolder,haHolder1,hPDE⟩ :=
    exists_first_log_uniform_source_actual_ambient_chart_scalar_extension
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 f0 J0 J1 hJ1
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore z0 hP0K hχP0 hOrth
  let P0 := joinTangentialNormal (z0,0)
  have hP0 : P0 (Fin.last m) = 0 := by simp [P0]
  have hPT : P0 ∈ (A0.chart aChart).target := hKt (interior_subset hP0K)
  obtain ⟨δ,hδ,hRoomSource,hRoomImage⟩ :=
    exists_actual_physical_closed_ball_chart_room (A0.chart aChart)
      hE.continuous P0 hPT r hr
  let Kphys := closedBall ((A0.chart aChart).symm P0) δ
  have hImage : MapsTo (fun x => (A0.chart aChart) x) Kphys (closedBall P0 r) :=
    fun x hx => ball_subset_closedBall (hRoomImage hx)
  let M0 : ℝ≥0 := ‖f0 ((A0.chart aChart).symm P0)‖₊
  obtain ⟨Mphys,Nphys,Cphys,hComp⟩ :=
    exists_uniform_actual_smooth_scalar_composition_bounds
      (fun x => (A0.chart aChart) x) hE Kphys
      (isCompact_closedBall _ _) P0 r hr.le hImage M0 Njet Aext aHolder haHolder1.le
  have hSide : ∀ x ∈ (A0.chart aChart).source,
      x ∈ Ω ↔ 0 < (A0.chart aChart) x (Fin.last m) := by
    intro x hx
    exact A0.chart_mem_iff_upper aChart x hx
  have hFace := actual_chart_normal_coordinate_zero_on_frontier Ω A0.isOpen
    (A0.chart aChart) hE.continuous hSide
  refine ⟨δ,aHolder,Cphys,Mphys,Nphys,hδ,haHolder,haHolder1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨v,Gc,hv,hGc,hva,hGa,hDv,g,hg,hgHolder,hgAnchor,hgUpper,hgFace⟩ :=
    hPDE b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  have hgP : ‖g P0‖ ≤ M0 := by
    rw [hgFace ⟨mem_closedBall_self hr.le,hP0⟩]
    exact le_rfl
  obtain ⟨hFC,hFValue,hFNorm,hFHolder⟩ := hComp g hg hgP hgAnchor hgHolder
  let F := fun x => g ((A0.chart aChart) x)
  refine ⟨v,Gc,hv,hGc,hva,hGa,hDv,F,hFC,hFHolder,hFValue,hFNorm,?_,?_⟩
  · intro x hx
    have hxS := hRoomSource hx.1
    have hxU : (A0.chart aChart) x ∈ HalfSpace.upper (m+1) :=
      (A0.chart_mem_iff_upper aChart x hxS).mp hx.2
    change g ((A0.chart aChart) x) = v x
    rw [hgUpper ⟨ball_subset_closedBall (hRoomImage hx.1),hxU⟩]
    exact congrArg v ((A0.chart aChart).left_inv hxS)
  · intro x hx
    have hxS := hRoomSource hx.1
    have hx0 := hFace x ⟨hx.2,hxS⟩
    change g ((A0.chart aChart) x) = f0 x
    rw [hgFace ⟨ball_subset_closedBall (hRoomImage hx.1),hx0⟩]
    exact congrArg f0 ((A0.chart aChart).left_inv hxS)

end WeightedCalderon.CriticalRegularity
