module
public import FirstLogSourceActualClosedBoundaryScalarJet
public import ActualLocalHalfspaceScalarExtension
public import ClosedHalfspaceJetNorm
public import CompactSmoothMapBounds
public import ContinuousOpenRange

/-! First-log uniform adaptation by Codex AI: constants before EVERY coefficient, physical-domain J0/J1 only. Attributed original proof. The original weighted capped PDE constructs ONE actual ambient scalar C1
extension in the genuine native CHART coordinates, with the SAME positive
Holder exponent and a uniform derivative anchor bound. Every closed jet,
trace, scalar cutoff and reflection premise is discharged internally.
The physical gradient cap and actual inverse-chart derivative budgets bound
the true jet on the closed patch. Constants precede every epsilon/L/state.
This is a chart-global scalar extension. A complete normal-chart atlas and
physical finite assembly, uncapped limits and coefficient-family uniformity
are separate. Codex AI; attributed prior proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_actual_ambient_chart_scalar_extension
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
    ∃ (r : ℝ) (aHolder Aext Njet : ℝ≥0),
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
        ∃ g : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
          ContDiff ℝ 1 g ∧ HolderWith Aext aHolder (fderiv ℝ g) ∧
          ‖fderiv ℝ g (joinTangentialNormal (z0,0))‖ ≤ Njet ∧
          EqOn g vc
            (closedBall (joinTangentialNormal (z0,0)) r ∩ HalfSpace.upper (m+1)) ∧
          EqOn g (fun y => f0 ((A0.chart aChart).symm y))
            (closedBall (joinTangentialNormal (z0,0)) r ∩ {y | y (Fin.last m) = 0}) := by
  classical
  obtain ⟨rJet,aHolder,Cholder,hrJet,haHolder,haHolder1,hPDE⟩ :=
    exists_first_log_uniform_source_actual_closed_boundary_scalar_jet
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 f0 J0 J1 hJ1
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore z0 hP0K hχP0 hOrth
  let P0 := joinTangentialNormal (z0,0)
  have hP0 : P0 (Fin.last m) = 0 := by simp [P0]
  obtain ⟨δ,hδ,hδK⟩ :=
    Metric.eventually_nhds_iff.mp ((mem_interior_iff_mem_nhds).mp hP0K)
  let rIn := min (rJet/2) (δ/2)
  have hrIn : 0 < rIn := lt_min (by positivity) (by positivity)
  have hrInJet : rIn ≤ rJet := (min_le_left _ _).trans (by linarith only [hrJet])
  have hrInδ : rIn ≤ δ/2 := min_le_right _ _
  have hBallK : ball P0 rIn ⊆ Kdatum := by
    intro y hy
    apply hδK
    have hd : dist y P0 < rIn := hy
    linarith only [hd,hrInδ,hδ]
  have hSubClosed : ball P0 rIn ∩ {x | 0 ≤ x (Fin.last m)} ⊆
      ball P0 rJet ∩ {x | 0 ≤ x (Fin.last m)} := by
    intro x hx
    exact ⟨ball_subset_ball hrInJet hx.1,hx.2⟩
  obtain ⟨S,Vmap,Ls,Lds,Bs,hS,hSc,hVm,hKVm,hSGerm,hLs,hLds,hBs,hSLip,hSDLip,hSNorm⟩ :=
    exists_actual_compact_smooth_map_near_compact
      (fun y => (A0.chart aChart).symm y) hEi
      (closedBall P0 rIn) (isCompact_closedBall P0 rIn)
  have hActualSNorm (x : EuclideanSpace ℝ (Fin (m+1)))
      (hx : x ∈ closedBall P0 rIn) :
      ‖fderiv ℝ (fun y => (A0.chart aChart).symm y) x‖ ≤ Bs := by
    have he := ((hSGerm x (hKVm hx)).fderiv (𝕜 := ℝ)).self_of_nhds
    rw [←he]
    exact hSNorm x
  let Njet : ℝ≥0 := ⟨Ncap,hNcap⟩*Bs
  let M0 : ℝ≥0 := ‖f0 ((A0.chart aChart).symm P0)‖₊
  obtain ⟨Aext,hExt⟩ := exists_uniform_actual_local_halfspace_scalar_C1_holder_extension
    P0 hP0 rIn hrIn M0 Njet Cholder aHolder haHolder haHolder1.le
  refine ⟨rIn/4,aHolder,Aext,Njet,by positivity,haHolder,haHolder1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨v,Gc,hv,hGc,hva,hGa,hDv,u,J,huVC,huF,huCont,hJCont,hJHolder,hJEq,hJet⟩ :=
    hPDE b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  let vc := fun y => v ((A0.chart aChart).symm y)
  have hGcNormAE : ∀ᵐ x ∂domainMeasure (m+1) Ω,x ∈ Ω → ‖Gc x-0‖ ≤ Ncap := by
    filter_upwards [hGa,hGlobal] with x he hn
    intro hx
    simpa only [he,sub_zero] using hn
  have hGcNorm : ∀ x ∈ Ω,‖Gc x‖ ≤ Ncap := by
    simpa only [sub_zero] using continuousOn_open_norm_bound_of_ae
      Ω Ω A0.isOpen subset_rfl Gc hGc 0 Ncap hGcNormAE
  have hOpenNorm : ∀ x ∈ ball P0 rIn ∩ HalfSpace.upper (m+1),‖J x‖ ≤ Njet := by
    intro x hx
    have hxK := hBallK hx.1
    have hxT := hKt hxK
    have hMap : (A0.chart aChart).symm x ∈ Ω := by
      apply ((A0.chart_mem_iff_upper aChart) _ ((A0.chart aChart).map_target hxT)).mpr
      simpa only [(A0.chart aChart).right_inv hxT] using hx.2
    have hDeriv : HasFDerivAt vc
        ((innerSL ℝ (Gc ((A0.chart aChart).symm x))).comp
          (fderiv ℝ (fun y => (A0.chart aChart).symm y) x)) x :=
      (hDv _ hMap).comp x ((hEi.differentiable (by simp) x).hasFDerivAt)
    rw [hJEq ⟨ball_subset_ball hrInJet hx.1,hx.2⟩,hDeriv.fderiv]
    calc
      _ ≤ ‖innerSL ℝ (Gc ((A0.chart aChart).symm x))‖*
          ‖fderiv ℝ (fun y => (A0.chart aChart).symm y) x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖Gc ((A0.chart aChart).symm x)‖*
          ‖fderiv ℝ (fun y => (A0.chart aChart).symm y) x‖ := by
        rw [innerSL_apply_norm]
      _ ≤ Ncap*(Bs : ℝ) := by
        exact mul_le_mul (hGcNorm _ hMap)
          (hActualSNorm x (ball_subset_closedBall hx.1))
          (norm_nonneg _) hNcap
      _ = (Njet : ℝ) := by rfl
  have hClosedNorm := actual_closed_halfspace_jet_norm_bound_of_open_bound J P0 rIn
    (Njet : ℝ) (hJCont.mono hSubClosed) hOpenNorm
  have huBase : ‖u P0‖ ≤ M0 := by
    rw [huF ⟨mem_ball_self hrJet,hP0⟩]
    exact le_rfl
  obtain ⟨g,hg,hgEq,hgHolder,hgP⟩ :=
    hExt u J huBase hClosedNorm (hJHolder.mono hSubClosed)
      (fun x hx => hJet x (hSubClosed hx))
  have hSmallJet (x : EuclideanSpace ℝ (Fin (m+1)))
      (hx : x ∈ closedBall P0 (rIn/4)) : x ∈ ball P0 rJet := by
    have hd : dist x P0 ≤ rIn/4 := hx
    change dist x P0 < rJet
    have hh : rIn/4 < rIn := by linarith only [hrIn]
    exact (hd.trans_lt hh).trans_le hrInJet
  refine ⟨v,Gc,hv,hGc,hva,hGa,hDv,g,hg,hgHolder,?_,?_,?_⟩
  · rw [hgP.fderiv]
    exact hClosedNorm P0 ⟨mem_ball_self hrIn,by change 0 ≤ P0 (Fin.last m); rw [hP0]⟩
  · intro x hx
    exact (hgEq ⟨hx.1,(show 0 ≤ x (Fin.last m) from le_of_lt hx.2)⟩).trans
      (huVC ⟨hSmallJet x hx.1,hx.2⟩)
  · intro x hx
    exact (hgEq ⟨hx.1,(show 0 ≤ x (Fin.last m) by rw [hx.2])⟩).trans
      (huF ⟨hSmallJet x hx.1,hx.2⟩)

end WeightedCalderon.CriticalRegularity
