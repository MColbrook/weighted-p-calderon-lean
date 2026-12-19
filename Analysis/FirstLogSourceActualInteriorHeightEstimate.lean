module
public import FirstLogCappedChartHolderRepresentativeTransfer
public import SourceBoundaryLocalBallBudget
public import NativeClassicalGradientRanges

/-! First-log uniform adaptation by Codex AI; constants before EVERY coefficient, only physical-domain first jets. Attributed original proof. The actual source geometry and capped weak PDE give normalized chart
gradient estimates at the true boundary height for EVERY true C1 representative
of the SAME weak solution. The physical ball, its open image and all local
bounds are derived; no local physical ball or Holder certificate is supplied.
The global weak-gradient cap Ncap supplies the genuine local physical cap.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_source_uniform_height_gradient_estimate
    {m : ℕ} [Fact (0 < m+1)] {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) (aChart : Fin A0.N)
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart aChart).symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ (A0.chart aChart).target)
    (p : ℝ) (hp : 1<p) (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (Ncap E0 : ℝ) (hNcap : 0 ≤ Ncap) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    ∃ (r0 cRoom κ Ci : ℝ) (ai : ℝ≥0),
      0 < r0 ∧ r0 ≤ 1 ∧ 0 < cRoom ∧ cRoom ≤ 1/4 ∧
      0 < κ ∧ κ ≤ 1/8 ∧ 0 < Ci ∧ 0 < ai ∧ ai < 1 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn (m+1) 1 2 Ω,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
          (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
          ∂domainMeasure (m+1) Ω) = 0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure (m+1) Ω) ≤ E0 →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖ ≤ Ncap) →
      ∀ v : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      ContDiffOn ℝ 1 v Ω →
      v =ᵐ[domainMeasure (m+1) Ω] wkpBaseCoordinateCLM U →
      ∀ (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
        (G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G ∈ wkp0SubmoduleOn,
      ∀ (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (hξ : tsupport ξ.toFun ⊆ (A0.chart aChart).target),
      (∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1) →
      (∀ y ∈ K,η.toFun =ᶠ[nhds y] 1) →
      ∀ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1≤2) W =
        (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
          (A0.chart_contDiff aChart) (A0.chart_symm_contDiff aChart)
          (A0.chart_target_bounded aChart) (A0.chart_mem_iff_upper aChart)
          ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
          WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) →
      let H := nativeChartDatumH2 (A0.chart aChart) hEi f0 hf0 η
      ∀ amp : ℝ,0 ≤ amp →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),0 < R → R ≤ r0 →
      ball (joinTangentialNormal (z,0)) (4*R) ⊆ K →
      (∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y ∈ ball (joinTangentialNormal (z,0)) (4*R) →
        |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y| ≤ amp) →
      ∀ x ∈ ball (joinTangentialNormal (z,0)) (cRoom*R),0 < x (Fin.last m) →
      ∀ y ∈ closedBall x (κ*x (Fin.last m)),
        ‖gradient (fun z => v ((A0.chart aChart).symm z)) x-
          gradient (fun z => v ((A0.chart aChart).symm z)) y‖ ≤
            Ci*(dist x y/x (Fin.last m))^(ai : ℝ) := by
  classical
  obtain ⟨rgeom,Cgeo,Dlocal,cRoom0,hrgeom,hrgeom1,hCgeo,hDlocal,hDlocal1,
      hcRoom0,hcRoom01,hGeometry⟩ :=
    exists_actual_source_boundary_local_ball_and_cap_budget A0 aChart K hK hKt
  obtain ⟨rInt,ηc,Cint,ai,hrInt,hrInt1,hηc,hηc1,hCint,hai,hai1,hTransfer⟩ :=
    exists_first_log_uniform_capped_chart_holder_for_every_true_C1_representative
      A0.isOpen hΩb hΩne (fun y => (A0.chart aChart).symm y) hEi K hK
      p (1/4) hp (by norm_num) (by norm_num) J0 J1 hJ1 Ncap hNcap E0 hE0 hq2 hq
      (k0 := 1/2) (k1 := 3/4) (by norm_num) (by norm_num) (by norm_num)
  have hCg : 0 < Cgeo := zero_lt_one.trans_le hCgeo
  let κ : ℝ := min (1/8) (ηc/(16*Cgeo))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ8 : κ ≤ 1/8 := min_le_left _ _
  have hκη : κ ≤ ηc/(16*Cgeo) := min_le_right _ _
  let cRoom : ℝ := cRoom0/4
  have hcRoom : 0 < cRoom := by dsimp only [cRoom]; positivity
  have hcRoomQuarter : cRoom ≤ 1/4 := by dsimp only [cRoom]; linarith only [hcRoom01]
  have hcRoomLe : cRoom ≤ cRoom0 := by dsimp only [cRoom]; linarith only [hcRoom0]
  let r0 : ℝ := min rgeom rInt
  let μ : ℝ := Ncap+1
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  let Ci : ℝ := (Cint : ℝ)*μ*(4*Cgeo)^(ai : ℝ)
  have hCi : 0 < Ci := by dsimp only [Ci]; positivity
  refine ⟨r0,cRoom,κ,Ci,ai,lt_min hrgeom hrInt,(min_le_left _ _).trans hrgeom1,
    hcRoom,hcRoomQuarter,hκ,hκ8,hCi,hai,hai1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U hWeak hEnergy hGlobal v hv hva f0 hf0 G hG htrace
    ξ η hξ hξcore hηcore W hW H amp hamp z R hR hRr0 hBall4 hLocal x hx ht y hy
  let P := joinTangentialNormal (z,0)
  let t : ℝ := x (Fin.last m)
  let ρ : ℝ := t/(4*Cgeo)
  let T := ball x (2*κ*t)
  have htpos : 0 < t := ht
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hPnormal : P (Fin.last m) = 0 := by simp only [P,joinTangentialNormal_last]
  have htDist : t ≤ dist x P := by
    have hh := PiLp.norm_apply_le (x-P) (Fin.last m)
    have he : |t| ≤ dist x P := by
      simpa only [t,Real.norm_eq_abs,PiLp.sub_apply,hPnormal,sub_zero,dist_eq_norm] using hh
    exact (le_abs_self t).trans he
  have htR : t ≤ R := htDist.trans ((mem_ball.mp hx).le.trans
    (mul_le_of_le_one_left hR.le (hcRoomQuarter.trans (by norm_num))))
  have hxGeom : x ∈ ball P (cRoom0*R) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right hcRoomLe hR.le) hx
  obtain ⟨hClosed,hUnusedLocal⟩ := hGeometry hΩb hEi f0 hf0 U G hG htrace ξ η hξ
    hξcore hηcore W hW amp hamp z R hR (hRr0.trans (min_le_left _ _)) hBall4 hLocal x hxGeom ht
  have hxK : x ∈ K := hBall4 (ball_subset_ball (by nlinarith only [hcRoomQuarter,hR]) hx)
  have hρInt : ρ ≤ rInt :=
    (div_le_self htpos.le (by linarith only [hCgeo] : 1 ≤ 4*Cgeo)).trans
      (htR.trans (hRr0.trans (min_le_right _ _)))
  have hBallΩ : ball ((A0.chart aChart).symm x) ρ ⊆ Ω := ball_subset_closedBall.trans hClosed
  have hLocalμ : ∀ᵐ w ∂domainMeasure (m+1) (ball ((A0.chart aChart).symm x) ρ),
      ‖wkpGradientCLM U w‖ ≤ μ :=
    (hGlobal.filter_mono (ae_mono (domainMeasure_le hBallΩ))).mono
      (fun w hw => hw.trans (by dsimp only [μ]; linarith))
  have hTBall : T ⊆ ball x (ηc*ρ) := by
    apply ball_subset_ball
    have hh := (le_div_iff₀ (by positivity : 0 < 16*Cgeo)).mp hκη
    dsimp only [ρ,T]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < 4*Cgeo)).mpr
    nlinarith only [hh,htpos,hηc]
  have hTUpper : T ⊆ HalfSpace.upper (m+1) := by
    intro w hw
    have hn := PiLp.norm_apply_le (w-x) (Fin.last m)
    have habs : |w (Fin.last m)-t| ≤ dist w x := by
      simpa only [t,Real.norm_eq_abs,PiLp.sub_apply,dist_eq_norm] using hn
    have hd := mem_ball.mp hw
    change 0 < w (Fin.last m)
    have hh := (abs_le.mp habs).1
    nlinarith only [hh,hd,hκ8,htpos]
  have hTK : T ⊆ K := by
    intro w hw
    apply hBall4
    apply mem_ball.mpr
    have hd := mem_ball.mp hw
    have hx' := mem_ball.mp hx
    have hh := dist_triangle w x P
    nlinarith only [hd,hx',hh,htR,hκ8,hcRoomQuarter,hR,htpos]
  have hMap : MapsTo (fun y => (A0.chart aChart).symm y) T Ω := by
    intro w hw
    have hwT := hKt (hTK hw)
    apply ((A0.chart_mem_iff_upper aChart) _ ((A0.chart aChart).map_target hwT)).mpr
    simpa only [(A0.chart aChart).right_inv hwT] using hTUpper hw
  have hHolder := hTransfer b hb hbc hb0 hb1 ε L hε hε1 hL U hWeak hEnergy hGlobal v hv hva x ρ hxK
    hρ hρInt hClosed μ hμ hLocalμ T isOpen_ball hTBall hMap
  have hxT : x ∈ T := mem_ball_self (by positivity)
  have hyT : y ∈ T := by
    apply mem_ball.mpr
    have hy' := mem_closedBall.mp hy
    have hh : 0 < κ*t := mul_pos hκ htpos
    nlinarith only [hy',hh]
  have hBound : ‖fderiv ℝ (fun z => v ((A0.chart aChart).symm z)) x-
      fderiv ℝ (fun z => v ((A0.chart aChart).symm z)) y‖ ≤
      (Real.toNNReal ((Cint : ℝ)*μ/ρ^(ai : ℝ)) : ℝ)*dist x y^(ai : ℝ) := by
    simpa only [dist_eq_norm,Function.comp_def] using hHolder.dist_le hxT hyT
  have hNormEq : ‖gradient (fun z => v ((A0.chart aChart).symm z)) x-
      gradient (fun z => v ((A0.chart aChart).symm z)) y‖ =
      ‖fderiv ℝ (fun z => v ((A0.chart aChart).symm z)) x-
        fderiv ℝ (fun z => v ((A0.chart aChart).symm z)) y‖ :=
    norm_gradient_sub_riesz_eq_fderiv_sub _ x (fderiv ℝ (fun z => v ((A0.chart aChart).symm z)) y)
  rw [hNormEq]
  apply hBound.trans_eq
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [Real.div_rpow dist_nonneg htpos.le]
  dsimp only [Ci,ρ,t]
  rw [Real.div_rpow htpos.le (by positivity : 0 ≤ 4*Cgeo)]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos htpos (ai : ℝ)),
    ne_of_gt (Real.rpow_pos_of_pos (by positivity : 0 < 4*Cgeo) (ai : ℝ))] <;> ring

end WeightedCalderon.CriticalRegularity
