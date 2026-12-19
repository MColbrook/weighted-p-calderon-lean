module
public import ActualBootstrapChartNormalFlux
public import ActualCompactFiniteNormalFluxScalar
public import ActualSmoothShiftedChartSourceJoint

/-! ORIGINAL retained-state higher normal-flux successor. The SAME actual
chart H2 graph, original physical source and local weak law CONSTRUCT
native H1 flux Q, native forcing, true base/tangent rows and actual joint
source readings internally. Only actual higher G/real tangent SCALARS with
their ACTUAL top jets and true closed-core value readings are induction
inputs. No caller Q/f/H/range/PDE/coefficient certificate. Derivative data
come from the original PDE, not an invented gradient. Codex AI
Codex AI; the accepted Root original C1 normal-flux source
construction is reused with attribution and composed with the new genuine
finite scalar normal-flux gain. No complete all-order induction is asserted. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear
open WeightedCalderon.WeakProblem
open scoped NNReal ENNReal InnerProductSpace ContDiff Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 24000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_actual_bootstrap_chart_finite_normal_flux
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (k : ℕ) (r : ℝ) (hr : 0<r) (hrR : r ≤ s.R)
    (w : X → ℝ) (hwEq : w=(fun y => s.η.toFun y*
      (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
    (Gh : X → X) (hGh : ContDiff ℝ k Gh)
    (hGEq : EqOn Gh (gradient w)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}))
    (θ : Fin (m+1) → X → ℝ)
    (hθ : ∀ j,j≠Fin.last m → ContDiff ℝ (k+1) (θ j))
    (hθEq : ∀ j,j≠Fin.last m → EqOn (θ j) (fun y => gradient w y j)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}))
    (CG Cθ a : ℝ≥0) (ha : 0<a) (ha1 : a<1)
    (hGhTop : HolderOnWith CG a (iteratedFDeriv ℝ k Gh)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}))
    (hθTop : ∀ j,j≠Fin.last m → HolderOnWith Cθ a
      (iteratedFDeriv ℝ (k+1) (θ j))
        (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)})) :
    ∃ (Z : X → ℝ) (A : ℝ≥0) (M : ℝ),
      ContDiff ℝ (k+1) Z ∧ HasCompactSupport Z ∧
      tsupport Z⊆ball ((s.atlas.chart s.index) P) (r/8) ∧
      HolderWith A a (iteratedFDeriv ℝ (k+1) Z) ∧
      EqOn Z (fun y => actualCenteredChartFlux (s.atlas.chart s.index) s.J (gradient f0)
        (y,gradient w y) (Fin.last m))
        (closedBall ((s.atlas.chart s.index) P) (r/32)∩{x | 0≤x (Fin.last m)}) ∧
      0≤M ∧ ∀ j≤k+1,∀ x,‖iteratedFDeriv ℝ j Z x‖≤M := by
  classical
  let E := s.atlas.chart s.index
  let P0 := E P
  let K := closedBall P0 r∩{x : X | 0≤x (Fin.last m)}
  let B := actualCenteredChartFlux E s.J (gradient f0)
  let O := E.target ×ˢ (univ : Set X)
  let fClass : X → ℝ := fun y => inverseChartJacobianWeight E y*
    actualClassicalShiftedSource s.J b f0 (E.symm y,gradient F (E.symm y))
  let fJoint := actualShiftedChartSourceJoint E s.J b f0
  have hHalfClosed : IsClosed {x : X | 0 ≤ x (Fin.last m)} :=
    isClosed_le continuous_const
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) (Fin.last m))
  have hKC : IsClosed K := isClosed_closedBall.inter hHalfClosed
  have hK : IsCompact K := (isCompact_closedBall P0 (r)).of_isClosed_subset hKC inter_subset_left
  have hHalfConv : Convex ℝ {x : X | 0 ≤ x (Fin.last m)} := by
    intro x hx y hy c d hc hd hcd
    change 0 ≤ (c • x+d • y) (Fin.last m)
    simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using
      add_nonneg (mul_nonneg hc hx) (mul_nonneg hd hy)
  have hConv : Convex ℝ K := (convex_closedBall P0 (r)).inter hHalfConv
  have hKOld : K ⊆ s.K := by
    intro y hy
    apply s.halfwindow
    refine ⟨?_,?_⟩
    · simpa [PDE.Common.lastIndex,Fin.last] using hy.2
    · have hd : dist y P0 ≤ r := hy.1
      change dist y P0 < 4*s.R
      linarith only [hd,hrR,s.R_pos]
  have hKχ : ∀ y∈K,y∈tsupport s.χ.toFun := by
    intro y hy
    apply subset_tsupport s.χ.toFun
    change s.χ.toFun y ≠ 0
    rw [s.inner_one y (s.K_subset (hKOld hy))]
    exact one_ne_zero
  have hKT : K ⊆ E.target := by
    intro y hy
    apply s.inner_support
    apply subset_tsupport s.χ.toFun
    change s.χ.toFun y ≠ 0
    rw [s.inner_one y (s.K_subset (hKOld hy))]
    exact one_ne_zero
  have hClosureK : closure (HalfSpace.upper (m+1)∩ball P0 (r)) ⊆ K := by
    apply closure_minimal _ hKC
    intro y hy
    refine ⟨ball_subset_closedBall hy.2,?_⟩
    have hy0 : 0 < y (PDE.Common.lastIndex (n := m+1)) := hy.1
    simpa [PDE.Common.lastIndex,Fin.last] using hy0.le
  have hdGrad : ContDiff ℝ ∞ (gradient f0) :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
      (hf0.fderiv_right (m := ∞) (by simp))
  have hO : IsOpen O := E.open_target.prod isOpen_univ
  have hB : ContDiffOn ℝ ∞ B O :=
    actual_centered_chart_flux_joint_smooth_on_target E s.chart_smooth s.inverse_smooth
      s.J (gradient f0) s.flux_smooth hdGrad
  obtain ⟨v,Kjet,hvEq,hv,hvc,hBaseW,hGradW,hKjet,hKjetO,hRangeJet⟩ :=
    exists_actual_classical_chart_H2_value_gradient_and_compact_range s.atlas s.index
      s.η s.χ s.outer_support s.inner_support s.V s.W s.chart_base
      (fun x => F x-f0 x) (hF.sub (hf0.of_le (by simp))) s.base_original
  have hvw : v=w := hvEq.trans hwEq.symm
  have hw : ContDiff ℝ 1 w := by simpa only [hvw] using hv
  have hBaseW' : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) s.W) : X → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))] w := by
    simpa only [hvw] using hBaseW
  have hGradW' : (wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) s.W) : X → X)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))] gradient w := by
    simpa only [hvw] using hGradW
  obtain ⟨Q,fNative,hQ,hDQ,hfNative,hWeak⟩ :=
    exists_actual_native_chart_H1_flux_local_equation s.atlas s.index
      s.chart_smooth s.inverse_smooth s.η s.χ s.outer_support s.inner_support s.actual_core
      s.V s.W s.chart_base s.J (gradient f0) s.flux_smooth hdGrad s.q s.σ
      s.rows_original s.local_weak Kjet hKjet hKjetO hRangeJet s.S s.inner_one
  let Dsmall := HalfSpace.upper (m+1)∩ball P0 (r)
  have hDs : IsOpen Dsmall := (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hDu : Dsmall ⊆ HalfSpace.upper (m+1) := inter_subset_left
  have hSub : SobolevSpace.domainMeasure (m+1) Dsmall ≤
      SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)) := domainMeasure_le hDu
  have hDK : Dsmall ⊆ K := subset_closure.trans hClosureK
  have hDχ : ∀ y ∈ Dsmall,y ∈ tsupport s.χ.toFun := by
    intro y hy
    apply subset_tsupport s.χ.toFun
    change s.χ.toFun y ≠ 0
    rw [s.inner_one y (s.K_subset (hKOld (hDK hy)))]
    exact one_ne_zero
  have hBaseQ : (wkpBaseCoordinateCLM (Q (Fin.last m)) : X → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Dsmall] fun y => B (y,gradient w y) (Fin.last m) := by
    filter_upwards [hQ.filter_mono (ae_mono hSub),hGradW'.filter_mono (ae_mono hSub),
      ae_restrict_mem hDs.measurableSet] with y hq hg hy
    simpa only [hg] using hq (hDχ y hy) (Fin.last m)
  have hσInv := actual_native_chart_inverse_target_ae_transport s.atlas s.index
    (s.σ : X → ℝ) (fun x => actualClassicalShiftedSource s.J b f0 (x,gradient F x)) s.source_original
  have hFN : (fNative : X → ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) Dsmall] fClass := by
    filter_upwards [hfNative.filter_mono (ae_mono hSub),hσInv.filter_mono (ae_mono hSub),
      ae_restrict_mem hDs.measurableSet] with y hf hs hy
    have ht := hKT (hDK hy)
    simpa only [fClass,inverseChartJacobianWeight,hs ht] using hf ht

  have hSourceRead (y : X) (hy : y∈K) :
      fJoint (y,gradient w y)=fClass y := by
    rw [hwEq]
    exact actual_shifted_chart_source_joint_on_classical_cutoff_core E
      (s.chart_smooth.of_le (by simp)) (s.inverse_smooth.of_le (by simp))
      s.J b f0 F hF (hf0.of_le (by simp)) s.η.toFun y (hKT hy)
        (s.actual_core y (hKχ y hy))
  have hFNJoint : (fNative : X → ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) Dsmall]
      fun y => fJoint (y,gradient w y) := by
    filter_upwards [hFN,ae_restrict_mem hDs.measurableSet] with y hy hym
    exact hy.trans (hSourceRead y (hDK hym)).symm
  have hθ1 : ∀ j,j≠Fin.last m → ContDiff ℝ 1 (θ j) :=
    fun j hj => (hθ j hj).of_le (by simp)
  have hTBase (k : Fin (m+1)) (hk : k ≠ Fin.last m) :
      (wkpBaseCoordinateCLM (partialDerivCLM k s.W) : X → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) Dsmall] θ k := by
    have hBT : wkpBaseCoordinateCLM (partialDerivCLM k s.W)=
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (lowerOrderCLM (by omega : 1≤2) s.W) := by
      rw [wkpBaseCoordinateCLM_partialDerivCLM]
      rfl
    rw [hBT]
    have hPartial := wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn
      (HalfSpace.isOpen_upper (m+1)) (lowerOrderCLM (by omega : 1≤2) s.W) hw.contDiffOn hBaseW' k
    filter_upwards [hPartial.filter_mono (ae_mono hSub),ae_restrict_mem hDs.measurableSet]
      with y hpart hy
    exact hpart.trans ((PDE.gradient_apply_eq_partialDeriv w y k).symm.trans
      (hθEq k hk (hDK hy)).symm)
  have hRows : ∀ k,k ≠ Fin.last m → ∀ i,
      (wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i) : X → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) Dsmall] fun y =>
          fderiv ℝ B (y,gradient w y) (EuclideanSpace.single k 1,gradient (θ k) y) i := by
    intro k hk
    apply actual_native_tangential_flux_rows_of_classical_tangent hDs hDu s.W Q B w (θ k)
      (hθ1 k hk).contDiffOn k (hGradW'.filter_mono (ae_mono hSub)) (hTBase k hk)
    intro i
    filter_upwards [hDQ.filter_mono (ae_mono hSub),ae_restrict_mem hDs.measurableSet] with y hd hy
    exact hd (hDχ y hy) i k
  have hWeakSmall : ∀ V : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y ∉ ball P0 (r) → baseCoordCLM V y=0) →
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪fNative,baseCoordCLM V⟫_ℝ := by
    intro V hV
    apply hWeak
    filter_upwards [hV,ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet] with y hy hu
    intro hs
    apply hy
    intro hb
    exact hs (s.K_subset (hKOld (hDK ⟨hu,hb⟩)))
  have hP0 : P0 (Fin.last m)=0 := by
    have hb0 := s.chart_point_boundary
    change P0 (PDE.Common.lastIndex (n := m+1))=0 at hb0
    simpa [PDE.Common.lastIndex,Fin.last] using hb0

  have hfJoint : ContDiffOn ℝ ∞ fJoint O :=
    actual_shifted_chart_source_joint_smooth_on_target E s.chart_smooth s.inverse_smooth
      s.J b f0 s.flux_smooth hb hf0
  obtain ⟨Z,A,M,hZ,hZc,hZSupport,hZTop,hZEq,hM,hBounds⟩ :=
    exists_actual_compact_finite_joint_normal_flux_scalar
      k P0 hP0 r hr K hK hConv (Subset.refl _) w Gh hGh hGEq θ hθ
        CG Cθ a ha ha1 hGhTop hθTop B fJoint O hO hB hfJoint
          (fun y hy => ⟨hKT hy,mem_univ _⟩)
          Q fNative hWeakSmall hBaseQ hFNJoint hRows
  exact ⟨Z,A,M,hZ,hZc,hZSupport,hZTop,hZEq,hM,hBounds⟩

end WeightedCalderon.CriticalRegularity
