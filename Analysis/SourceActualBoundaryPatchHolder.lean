module
public import SourceActualBoundaryGradientTraceLimit
public import SourceActualInteriorHeightEstimate
public import HeightOscillationHolder
public import SourceUniversalPointwiseBoundaryGradientPower
public import ActualUpperTraceLimit
public import SourceUniversalBoundaryGradientPower
public import ContinuousOpenRangeConsequences
public import SourceActualBoundaryGradientTraceLimit
public import SourceActualInteriorHeightEstimate
public import HeightOscillationHolder
public import SourceUniversalPointwiseBoundaryGradientPower
public import ActualUpperTraceLimit
public import SourceUniversalBoundaryGradientPowerAlternative
public import ForcedDropVectorPowerRange
public import SourceJointAnnulusFullNormalSystem
public import SourceNoncriticalBoundaryFullGradientPower
public import NativeClassicalGradientRanges
public import SourceUniversalJointAnnulusAlternative
public import SourceFullNormalSystem

/-! The original weighted capped weak PDE constructs a genuine pairwise Holder
gradient on a true boundary patch, and the SAME scalar has its prescribed
Dirichlet limit at every face centre of the patch. The actual source boundary
power and actual PDE height estimates are BOTH discharged internally. Fixed
radii, exponent and Holder constant precede all regularizations and solutions.
The real smooth chart/core and all-face normal orthogonality remain explicit
geometric inputs, supplied by separate actual normal-chart construction.
No boundary gradient Holder, trace, C1 or oscillation certificate is supplied.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_original_weight_source_actual_boundary_patch_holder_and_trace
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (aChart : Fin A0.N)
    (hE : ContDiff ℝ ∞ (fun x => A0.chart aChart x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart aChart).symm y))
    (p θpde : ℝ) (hp : 1<p) (hθpde : 0<θpde) (hθpde1 : θpde≤1)
    (γ f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : IsOpen O) (hclO : closure Ω⊆O)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x∈O,0<γ x)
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
    : ∃ b : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ x ∈ Ω, Real.exp (b x) = γ x) ∧
    ∃ (R cPatch : ℝ) (aHolder Cholder : ℝ≥0),
      0 < R ∧ R ≤ 1/4 ∧ 0 < cPatch ∧ cPatch ≤ 1/4 ∧ 0 < aHolder ∧ aHolder < 1 ∧
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
        Integrable (nativeCappedFluxPair p γ ε L U w) (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p γ ε L U w x ∂domainMeasure (m+1) Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure (m+1) Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∃ (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        (Gc : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1))),
        ContDiffOn ℝ 1 v Ω ∧ ContinuousOn Gc Ω ∧
        v =ᵐ[domainMeasure (m+1) Ω] wkpBaseCoordinateCLM U ∧
        Gc =ᵐ[domainMeasure (m+1) Ω] wkpGradientCLM U ∧
        (∀ x ∈ Ω,HasFDerivAt v (innerSL ℝ (Gc x)) x) ∧
        let vc := fun y => v ((A0.chart aChart).symm y)
        HolderOnWith Cholder aHolder (gradient vc)
          (ball (joinTangentialNormal (z0,0)) (cPatch*R) ∩ HalfSpace.upper (m+1)) ∧
        ∀ z : EuclideanSpace ℝ (Fin m),
          joinTangentialNormal (z,0) ∈ ball (joinTangentialNormal (z0,0)) (cPatch*R) →
          Tendsto vc (nhdsWithin (joinTangentialNormal (z,0)) (HalfSpace.upper (m+1)))
            (nhds (f0 ((A0.chart aChart).symm (joinTangentialNormal (z,0))))) := by
  classical
  obtain ⟨b,hb,hbc,hWeight,hRest⟩ :=
    exists_original_weight_source_boundary_gradient_power_and_actual_trace_limit
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 γ f0 O hO hclO hγ hγpos
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore
  refine ⟨b,hb,hbc,hWeight,?_⟩
  obtain ⟨Pflat,cValue,Bamp,cPower,Cpower,rSource,bPower,hFlat,hcValue,hcValue1,
    hBamp,hcPower,hcPower1,hCpower,hrSource,hrSourceQuarter,hbPower,hbPower1,hSource⟩ := hRest
  obtain ⟨rHeight,cRoom,κ,Ci,ai,hrHeight,hrHeight1,hcRoom,hcRoomQuarter,
      hκ,hκ8,hCi,hai,hai1,hActualHeight⟩ :=
    exists_actual_capped_source_uniform_height_gradient_estimate A0 hΩb hΩne aChart hEi
      Kdatum hKdatum hKt p hp b hb hbc Ncap E0 hNcap hE0 hq2 hq
  let P0 := joinTangentialNormal (z0,0)
  have hRoom : ∀ᶠ x in nhds P0,x ∈ Kdatum ∧ χ x = 1 := by
    filter_upwards [(mem_interior_iff_mem_nhds).mp hP0K,hχP0] with x hx hχx
    exact ⟨hx,hχx⟩
  obtain ⟨δ,hδ,hδRoom⟩ := Metric.eventually_nhds_iff.mp hRoom
  let R : ℝ := min rSource (min rHeight (min (δ/16) 1))
  have hR : 0 < R := lt_min hrSource (lt_min hrHeight (lt_min (by positivity) zero_lt_one))
  have hRRSource : R ≤ rSource := min_le_left _ _
  have hRRHeight : R ≤ rHeight := (min_le_right _ _).trans (min_le_left _ _)
  have hRRδ : R ≤ δ/16 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hRquarter : R ≤ 1/4 := hRRSource.trans hrSourceQuarter
  have hBall8 (x) (hx : x ∈ ball P0 (8*R)) : x ∈ Kdatum ∧ χ x = 1 := by
    apply hδRoom
    have hh := mem_ball.mp hx
    linarith only [hh,hRRδ,hδ]
  let Cp : ℝ := max ‖Pflat‖ 1
  have hCp1 : 1 ≤ Cp := le_max_right _ _
  have hCp : 0 < Cp := zero_lt_one.trans_le hCp1
  let cPatch : ℝ := min (cRoom/4) (min (cPower/16) (1/(16*Cp)))
  have hcPatch : 0 < cPatch := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcPatchRoom : cPatch ≤ cRoom/4 := min_le_left _ _
  have hcPatchPower : cPatch ≤ cPower/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hcPatchCp : cPatch ≤ 1/(16*Cp) := (min_le_right _ _).trans (min_le_right _ _)
  have hcPatchQuarter : cPatch ≤ 1/4 := hcPatchRoom.trans (by linarith only [hcRoomQuarter])
  have hcPatchRoom' : cPatch ≤ cRoom := hcPatchRoom.trans (by linarith only [hcRoom])
  let Cb : ℝ := 2*Cpower*Bamp*(2/R)^(bPower : ℝ)
  have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
  obtain ⟨aHolder,Cholder,haHolder,haHolder1,hHolder⟩ :=
    exists_holder_of_boundary_oscillation_and_actual_height_estimate
      (X := EuclideanSpace ℝ (Fin (m+1))) (F := EuclideanSpace ℝ (Fin (m+1)))
      ai bPower hai hbPower hai1 κ Cb Ci hκ (hκ8.trans (by norm_num)) hCb hCi.le
  refine ⟨R,cPatch,aHolder,Cholder,hR,hRquarter,hcPatch,hcPatchQuarter,haHolder,haHolder1,?_⟩
  intro ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨W,v,Gc,hW0,hW,hv,hGc,hva,hGa,hDv,hvc,hCoreCap,hPoint⟩ :=
    hSource ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  let vc := fun y => v ((A0.chart aChart).symm y)
  let S := ball P0 (cPatch*R) ∩ HalfSpace.upper (m+1)
  let Core := interior Kdatum ∩ HalfSpace.upper (m+1)
  let H := nativeChartDatumH2 (A0.chart aChart) hEi f0 hf0 η
  have hCore : IsOpen Core := isOpen_interior.inter (HalfSpace.isOpen_upper (m+1))
  obtain ⟨hvcCore,hvcAE,hvcGrad,hvcFirst⟩ :=
    actual_native_chart_C1_representative_and_first_fields_on_core A0 aChart hEi f0 hf0 U G hG
      htrace ξ η hξtarget Kdatum hKt (fun y hy => (hξcore y hy).self_of_nhds)
      (fun y hy => (hηcore y hy).self_of_nhds) W hW v hv hva Core hCore inter_subset_right
      (inter_subset_left.trans interior_subset)
  have hFirst := actual_native_C1_first_fields_ae_on_open_upper_core (W+H) vc Core hCore
    inter_subset_right hvcCore hvcAE
  have hBall4 : ball P0 (4*R) ⊆ Kdatum :=
    fun x hx => (hBall8 x (ball_subset_ball (by linarith only [hR] : 4*R ≤ 8*R) hx)).1
  have hBallInterior : ball P0 (4*R) ⊆ interior Kdatum :=
    isOpen_ball.subset_interior_iff.mpr hBall4
  have hNativeCap (i) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ ball P0 (4*R) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ Bamp := by
    filter_upwards [hFirst i,hCoreCap i,
      ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet] with x hi hc hxU hx
    have hxCore : x ∈ Core := ⟨hBallInterior hx,hxU⟩
    rw [←hi hxCore,←PDE.gradient_apply_eq_partialDeriv vc x i]
    exact hc hxCore.1
  have hWeightAE : ∀ᵐ x ∂domainMeasure (m+1) Ω,Real.exp (b x) = γ x := by
    filter_upwards [ae_restrict_mem A0.isOpen.measurableSet] with x hx
    exact hWeight x hx
  have hWeakB : ∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
        (domainMeasure (m+1) Ω) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
        ∂domainMeasure (m+1) Ω) = 0 := by
    intro w
    have hpairs : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w
        =ᵐ[domainMeasure (m+1) Ω] nativeCappedFluxPair p γ ε L U w := by
      filter_upwards [hWeightAE] with x hx
      simp only [nativeCappedFluxPair,hx]
    exact ⟨(hWeak w).1.congr hpairs.symm,(integral_congr_ae hpairs).trans (hWeak w).2⟩
  have hHeight := hActualHeight ε L hε hε1 hL U hWeakB hEnergy hGlobal v hv hva
    f0 hf0 G hG htrace ξ η hξtarget hξcore hηcore W hW Bamp hBamp.le
    z0 R hR hRRHeight hBall4 hNativeCap
  have hP0normal : P0 (Fin.last m) = 0 := by simp only [P0,joinTangentialNormal_last]
  have hPflat0 : Pflat P0 = P0 := by rw [hFlat P0]; simp only [P0,split_joinTangentialNormal]
  have hLast (x) : x (Fin.last m) ≤ dist x P0 := by
    have hh := PiLp.norm_apply_le (x-P0) (Fin.last m)
    have he : |x (Fin.last m)| ≤ dist x P0 := by
      simpa only [Real.norm_eq_abs,PiLp.sub_apply,hP0normal,sub_zero,dist_eq_norm] using hh
    exact (le_abs_self _).trans he
  have hOwnAdmissible (z : EuclideanSpace ℝ (Fin m))
      (hz : dist (joinTangentialNormal (z,0)) P0 ≤ R) :
      ball (joinTangentialNormal (z,0)) (4*R) ⊆ Kdatum ∧
      (∀ x ∈ ball (joinTangentialNormal (z,0)) (4*R),χ x = 1) ∧
      ∀ i : Fin (m+1),i ≠ Fin.last m →
        ⟪chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
          chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0))
            (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ = 0 := by
    have hSub : ball (joinTangentialNormal (z,0)) (4*R) ⊆ ball P0 (8*R) := by
      intro x hx
      apply mem_ball.mpr
      have hh := dist_triangle x (joinTangentialNormal (z,0)) P0
      have hd := mem_ball.mp hx
      linarith only [hh,hd,hz,hR]
    refine ⟨fun x hx => (hBall8 x (hSub hx)).1,fun x hx => (hBall8 x (hSub hx)).2,?_⟩
    apply hOrth z
    exact (hBall8 _ (mem_ball.mpr (lt_of_le_of_lt hz (by linarith only [hR])))).1
  refine ⟨v,Gc,hv,hGc,hva,hGa,hDv,?_,?_⟩
  · apply hHolder (gradient vc) S (fun x => x (Fin.last m))
    · intro x hx
      exact hx.2
    · intro x hx y hy
      have hh := dist_triangle x P0 y
      have hx' := mem_ball.mp hx.1
      have hy' : dist P0 y < cPatch*R := by simpa only [dist_comm] using mem_ball.mp hy.1
      nlinarith only [hh,hx',hy',hcPatchQuarter,hRquarter,hR]
    · intro x hx y hy
      let t : ℝ := x (Fin.last m)
      let d : ℝ := dist x y
      have ht : 0 < t := hx.2
      have htPatch : t ≤ cPatch*R := (hLast x).trans (mem_ball.mp hx.1).le
      have hdPatch : d ≤ 2*cPatch*R := by
        have hh := dist_triangle x P0 y
        have hx' := mem_ball.mp hx.1
        have hy' : dist P0 y < cPatch*R := by simpa only [dist_comm] using mem_ball.mp hy.1
        dsimp only [d]
        linarith only [hh,hx',hy']
      let z := (splitTangentialNormal x).1
      let Py := joinTangentialNormal (z,0)
      have hPy : Py = Pflat x := (hFlat x).symm
      have hPyDist : dist Py P0 ≤ R/16 := by
        have hd : dist Py P0 ≤ Cp*(cPatch*R) := by
          calc
            _ = ‖Pflat (x-P0)‖ := by rw [map_sub,hPflat0]; rw [hPy]; rfl
            _ ≤ ‖Pflat‖*‖x-P0‖ := Pflat.le_opNorm _
            _ ≤ Cp*(cPatch*R) := mul_le_mul (le_max_left _ _)
              (by simpa only [dist_eq_norm] using (mem_ball.mp hx.1).le) (norm_nonneg _) hCp.le
        have hc := (le_div_iff₀ (by positivity : 0 < 16*Cp)).mp hcPatchCp
        exact hd.trans (by nlinarith only [hc,hR])
      obtain ⟨hOwnBall,hOwnχ,hOwnOrth⟩ := hOwnAdmissible z (hPyDist.trans (by linarith only [hR]))
      obtain ⟨hOwnValue,hOwnLimit,hOwnPower⟩ := hPoint z R hR hRRSource hOwnBall hOwnχ hOwnOrth
      let rr : ℝ := 2*(t+d)
      have hrr : 0 < rr := by dsimp only [rr,d]; positivity
      have hrrPower : rr ≤ cPower*R := by
        have hc := mul_le_mul_of_nonneg_right hcPatchPower hR.le
        dsimp only [rr]
        nlinarith only [htPatch,hdPatch,hc,hcPower,hR]
      obtain ⟨q,hRange,hOsc⟩ := hOwnPower rr hrr hrrPower
      have hxPy : dist x Py = t := by
        have he : x-Pflat x = EuclideanSpace.single (Fin.last m) t := by
          rw [hFlat x]
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [t]
        rw [hPy,dist_eq_norm,he]
        simp [abs_of_pos ht]
      have hxOwn : x ∈ ball Py rr ∩ HalfSpace.upper (m+1) := by
        refine ⟨mem_ball.mpr ?_,hx.2⟩
        rw [hxPy]
        dsimp only [rr,d]
        linarith only [ht,dist_nonneg (x := x) (y := y)]
      have hyOwn : y ∈ ball Py rr ∩ HalfSpace.upper (m+1) := by
        refine ⟨mem_ball.mpr ?_,hy.2⟩
        have hh := dist_triangle y x Py
        rw [dist_comm y x,hxPy] at hh
        dsimp only [rr]
        linarith only [hh,ht,dist_nonneg (x := x) (y := y)]
      have he : rr/R = (2/R)*(t+d) := by dsimp only [rr]; ring
      exact (hOsc x hxOwn y hyOwn).trans_eq (by
        rw [he,Real.mul_rpow (div_nonneg (by norm_num) hR.le) (by dsimp only [d]; positivity)]
        dsimp only [Cb,t,d]
        ring)
    · intro x hx y hy hxy
      exact hHeight x
        (ball_subset_ball (mul_le_mul_of_nonneg_right hcPatchRoom' hR.le) hx.1)
        hx.2 y (mem_closedBall.mpr (by simpa only [dist_comm] using hxy))
  · intro z hz
    have hd : dist (joinTangentialNormal (z,0)) P0 ≤ R := (mem_ball.mp hz).le.trans
      (mul_le_of_le_one_left hR.le (hcPatchQuarter.trans (by norm_num)))
    obtain ⟨hOwnBall,hOwnχ,hOwnOrth⟩ := hOwnAdmissible z hd
    exact (hPoint z R hR hRRSource hOwnBall hOwnχ hOwnOrth).2.1

end WeightedCalderon.CriticalRegularity
