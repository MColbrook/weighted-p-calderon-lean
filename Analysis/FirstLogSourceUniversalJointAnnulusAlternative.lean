module
public import FirstLogSourceUniversalPhysicalGradientAlternative
public import FirstLogSourceDatumReferenceExhaustive
public import NativeJointGradientAnnulus
public import NativeNormalReferenceDominatesNormal
public import ProjectedDatumCoreGeometry

/-! First-log uniform family, EVERY tangent datum, constants before EVERY coefficient and physical-domain first jets only. Codex AI; attributed original composition retained. true forcing scale OR actual
component contraction OR COMMON physical annuli for BOTH the unknown full
gradient and the actual normal-reference field. Two proved source alternatives
are combined on the SAME H2 graph. The physical collar is pulled back through
the genuine inverse chart using the constructed compact image E.symm''K.
Both global starting budgets hold before taking their minimum; compact actual
chart bounds select D and theta BEFORE all states, amplitudes and radii.
No datum/unknown floor is inferred from the other.
Codex AI; accepted source alternatives and actual
trace-derived reference upper bounds are reused with attribution. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_universal_joint_annulus_or_component_drop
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
    :
    let H := nativeChartDatumH2 (A0.chart aChart) hEi f0 hf0 η
    ∃ Bamp Dscale θBand kdrop c Cscale r0 : ℝ,
      0 < Bamp ∧ 1 ≤ Dscale ∧ 0 < θBand ∧ θBand ≤ 1 ∧
      0 < kdrop ∧ kdrop < 1 ∧ 0 < c ∧ c ≤ 1/4 ∧
      0 < Cscale ∧ 0 < r0 ∧ r0 ≤ 1/4 ∧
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
      ∃ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
        lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn ∧
        lowerOrderCLM (by omega : 1≤2) W=
          (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
            (A0.chart_contDiff aChart) (A0.chart_symm_contDiff aChart)
            (A0.chart_target_bounded aChart) (A0.chart_mem_iff_upper aChart)
            ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
        (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y∈Kdatum →
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y‖≤Bamp) ∧
        ∀ amp : ℝ,0<amp → amp≤Bamp →
        ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),
        0<R → R≤r0 →
        ball (joinTangentialNormal (z,0)) (4*R)⊆Kdatum →
        (∀ y∈ball (joinTangentialNormal (z,0)) (4*R),χ y=1) →
        (∀ i : Fin (m+1),i≠Fin.last m →
          ⟪chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
            chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0))
              (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
        (∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y∈ball (joinTangentialNormal (z,0)) (4*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y|≤amp) →
        (amp ≤ Cscale*R) ∨
        (∀ i, ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y ∈ ball (joinTangentialNormal (z,0)) (R/2) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y| ≤ kdrop*amp) ∨
        let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
          ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
        let Z := nativeH1GradientField D (W+H)
        let Zref := nativeH1NormalReferenceField D W H (Fin.last m)
        ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y ∈ ball (joinTangentialNormal (z,0)) (c*R) →
          θBand*(Dscale*amp) ≤ ‖chartGradientMap (A0.chart aChart) y (Z.val (baseIndex (m+1) 1) y)‖ ∧
          ‖chartGradientMap (A0.chart aChart) y (Z.val (baseIndex (m+1) 1) y)‖ ≤ Dscale*amp ∧
          θBand*(Dscale*amp) ≤ ‖chartGradientMap (A0.chart aChart) y (Zref.val (baseIndex (m+1) 1) y)‖ ∧
          ‖chartGradientMap (A0.chart aChart) y (Zref.val (baseIndex (m+1) 1) y)‖ ≤ Dscale*amp := by
  classical
  let Kphys := (fun y => (A0.chart aChart).symm y) '' Kdatum
  have hKphys : IsCompact Kphys := hKdatum.image hEi.continuous
  have hKsource : Kphys ⊆ (A0.chart aChart).source := by
    rintro x ⟨y,hy,rfl⟩
    exact (A0.chart aChart).map_target (hKt hy)
  intro H
  obtain ⟨Bex,κN,κR,kex,δtan,Cex,rex,hBex,hκN,hκR,hκNkex,hkex1,
    hδtan,hCex,hrex,hExSource⟩ :=
    exists_first_log_uniform_source_exhaustive_reference_range_alternative
      hq2 hqtop hq A0 hΩb aChart hE hEi p hp f0 hf0 J0 J1 hJ1
      Ncap hNcap ξ η χ θcut hξtarget hξbound Kdatum V hKdatum hKt hV hKV
      hχK hξcore hηcore hθcore
  obtain ⟨Bu,κU,ku,cu,Cu,ru,hBu,hκU,hκUku,hku1,hcu,hcu1,hCu,hru,hruQuarter,hUSource⟩ :=
    exists_first_log_uniform_source_universal_physical_gradient_or_component_drop
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 f0 J0 J1 hJ1
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore Kphys hKphys hKsource
  let f := fun y => η y*f0 ((A0.chart aChart).symm y)
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  obtain ⟨Cr,hCr,hRefUpper⟩ := exists_actual_native_normal_reference_uniform_upper f hf Kdatum hKdatum
  obtain ⟨Pflat,hFlat⟩ := exists_actual_zero_normal_projection_clm (m := m)
  let Cπ : ℝ := max ‖Pflat‖ 1
  have hCπ1 : 1 ≤ Cπ := le_max_right _ _
  have hCπ : 0 < Cπ := zero_lt_one.trans_le hCπ1
  let κRef : ℝ := min κN κR
  have hκRef : 0 < κRef := lt_min hκN hκR
  obtain ⟨Dscale,θBand,hDscale,hθBand,hθBand1,hJoint⟩ :=
    exists_actual_native_joint_gradient_annulus_constants
      (A0.chart aChart) (hE.of_le (by simp)) (hEi.of_le (by simp))
      Kdatum hKdatum hKt κU κRef hκU hκRef
  let Bamp : ℝ := min Bu Bex
  have hBamp : 0 < Bamp := lt_min hBu hBex
  let kdrop : ℝ := max ku kex
  have hkdrop : 0 < kdrop := (hκU.trans hκUku).trans_le (le_max_left _ _)
  have hkdrop1 : kdrop < 1 := max_lt hku1 hkex1
  let c : ℝ := min (1/4) (min (cu/4) (cu/(4*Cπ)))
  have hc : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hcQuarter : c ≤ 1/4 := min_le_left _ _
  have hcPhys : c ≤ cu := by
    have hh : c ≤ cu/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hcProj : Cπ*c ≤ cu/4 := by
    have hh : c ≤ cu/(4*Cπ) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (by positivity : 0 < 4*Cπ)).mp hh
    nlinarith
  let Cscale : ℝ := max (max Cu Cex) Cr
  have hCscale : 0 < Cscale := hCr.trans_le (le_max_right _ _)
  have hCuScale : Cu ≤ Cscale := (le_max_left _ _).trans (le_max_left _ _)
  have hCexScale : Cex ≤ Cscale := (le_max_right _ _).trans (le_max_left _ _)
  have hCrScale : Cr ≤ Cscale := le_max_right _ _
  let r0 : ℝ := min (min ru rex) (1/4)
  have hr0 : 0 < r0 := lt_min (lt_min hru hrex) (by norm_num)
  have hr0Quarter : r0 ≤ 1/4 := min_le_right _ _
  refine ⟨Bamp,Dscale,θBand,kdrop,c,Cscale,r0,hBamp,hDscale,hθBand,hθBand1,
    hkdrop,hkdrop1,hc,hcQuarter,hCscale,hr0,hr0Quarter,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨W,hW0,hW,hRangeU,hAltU⟩ := hUSource b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨We,hWe0,hWe,hRangeE,hAltE⟩ := hExSource b hb hbc hb0 hb1 ε L hε hL U G hG htrace hWeak hGlobal
  have hWeq : We = W := by
    apply native_H2_lowerOrder_injective (HalfSpace.isOpen_upper (m+1))
    exact hWe.trans hW.symm
  rw [hWeq] at hRangeE hAltE
  have hRange : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ Kdatum →
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) x‖ ≤ Bamp := by
    filter_upwards [hRangeU,hRangeE] with x hu he hx
    exact le_min (hu hx) (he hx)
  refine ⟨W,hW0,hW,hRange,?_⟩
  intro amp hamp hampB z R hR hRr0 hBall4 hχBall hOrth hLocal
  by_cases hScale : amp ≤ Cscale*R
  · exact Or.inl hScale
  right
  let P := joinTangentialNormal (z,0)
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  have hRU : R ≤ ru := hRr0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hRE : R ≤ rex := hRr0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hRquarter : R ≤ 1/4 := hRr0.trans hr0Quarter
  have hampU : amp ≤ Bu := hampB.trans (min_le_left _ _)
  have hampE : amp ≤ Bex := hampB.trans (min_le_right _ _)
  have hPhysOrDrop := hAltU amp hamp hampU z R hR hRU hBall4 hχBall hOrth hLocal
  rcases hPhysOrDrop with hForceU | hPhys | hDropU
  · exact False.elim (hScale (hForceU.trans (mul_le_mul_of_nonneg_right hCuScale hR.le)))
  · have hBall2 : ball P (2*R) ⊆ ball P (4*R) := ball_subset_ball (by linarith)
    have hLocal2 (i) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (2*R) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ amp :=
      (hLocal i).mono (fun x hx he => hx (hBall2 he))
    have hExAlt := hAltE amp hamp hampE z R hR hRE (hBall2.trans hBall4)
      (fun x hx => hχBall x (hBall2 hx)) hOrth hLocal2
    have hRefOrDrop :
        (∀ i, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball P (R/2) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ kdrop*amp) ∨
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (R/2) →
          κRef*amp ≤ ‖(nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x‖) := by
      rcases hExAlt with hForceE | hNormal | hDropE | hRef
      · exact False.elim (hScale (hForceE.trans (mul_le_mul_of_nonneg_right hCexScale hR.le)))
      · right
        filter_upwards [hNormal,native_actual_normal_abs_le_reference_norm_ae D W H (Fin.last m)]
          with x hn hr hx
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hamp.le).trans ((hn hx).trans hr)
      · left
        intro i
        filter_upwards [hDropE i] with x hx he
        exact (hx he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hamp.le)
      · right
        filter_upwards [hRef] with x hx he
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hamp.le).trans (hx he).1
    rcases hRefOrDrop with hDrop | hRefFloor
    · exact Or.inl hDrop
    right
    let Sball := ball P (c*R)
    have hSmall4 : Sball ⊆ ball P (4*R) := ball_subset_ball (by nlinarith)
    have hSmall2 : Sball ⊆ ball P (R/2) := ball_subset_ball (by nlinarith)
    have hSmallR : Sball ⊆ ball P R := ball_subset_ball (by nlinarith)
    have hSK : Sball ⊆ Kdatum := hSmall4.trans hBall4
    have hPK : P ∈ Kdatum := hBall4 (mem_ball_self (by positivity))
    have hRefScale : Cr*R ≤ amp :=
      (mul_le_mul_of_nonneg_right hCrScale hR.le).trans (lt_of_not_ge hScale).le
    have hRefU := hRefUpper W H hW0
      (nativeChartDatumH2_base_ae (A0.chart aChart) hEi f0 hf0 η)
      amp hamp z R hR (by linarith) hRefScale hPK hLocal2
    have hRefFloorS := hRefFloor.mono (fun x hx he => hx (hSmall2 he))
    have hRefUpperS := hRefU.mono (fun x hx he => hx (hSmallR he))
    have hCapsS (i) := (hLocal i).mono (fun x hx he => hx (hSmall4 he))
    have hField : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        (nativeH1GradientField D (W+H)).val (baseIndex (m+1) 1) x =
          wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) x := by
      filter_upwards [ae_all_iff.mpr (nativeH1GradientField_component_ae D (W+H)),
        wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1≤2) (W+H))] with x hf hg
      apply PiLp.ext
      intro i
      rw [hf i,native_first_field_base_eq_lower_coordinate]
      exact (hg i).symm
    have hMatch := actual_chart_affine_H2_full_gradient_ae A0 hΩb aChart hEi f0 hf0
      U G hG htrace ξ η hξtarget Kdatum hKt hξcore hηcore W hW
    have hInv := actual_inverse_chart_source_predicate_ae A0 aChart _ hPhys
    have hPhysicalFloor : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ Sball → κU*amp ≤
          ‖chartGradientMap (A0.chart aChart) x
            ((nativeH1GradientField D (W+H)).val (baseIndex (m+1) 1) x)‖ := by
      filter_upwards [hInv,hField,hMatch,
        ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper (m+1))]
        with x hi hf hm hxU hx
      have hxK := hSK hx
      have hxT := hKt hxK
      have hxPhys : (A0.chart aChart).symm x ∈ Kphys := mem_image_of_mem _ hxK
      have hPflatP : Pflat P = P := by
        rw [hFlat P]
        simp only [P,split_joinTangentialNormal]
      have hTang : dist (splitTangentialNormal x).1 z < cu*R := by
        calc
          _ = dist (Pflat x) (Pflat P) := by
            rw [hFlat x,hPflatP]
            exact (dist_join_tangential_zero _ _).symm
          _ ≤ ‖Pflat‖*dist x P := by
            change ‖Pflat x-Pflat P‖ ≤ ‖Pflat‖*‖x-P‖
            rw [←map_sub]
            exact Pflat.le_opNorm _
          _ ≤ Cπ*dist x P := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
          _ < Cπ*(c*R) := mul_lt_mul_of_pos_left (mem_ball.mp hx) hCπ
          _ ≤ (cu/4)*R := by nlinarith only [mul_le_mul_of_nonneg_right hcProj hR.le]
          _ < cu*R := by nlinarith only [mul_pos hcu hR]
      have hPnormal : P (Fin.last m) = 0 := by simp only [P,joinTangentialNormal_last]
      have hLast : |x (Fin.last m)| ≤ dist x P := by
        have hh := PiLp.norm_apply_le (x-P) (Fin.last m)
        simpa only [Real.norm_eq_abs,PiLp.sub_apply,hPnormal,sub_zero,dist_eq_norm] using hh
      have hHeight : x (Fin.last m) ≤ cu*R :=
        (le_abs_self _).trans (hLast.trans ((mem_ball.mp hx).le.trans
          (mul_le_mul_of_nonneg_right hcPhys hR.le)))
      have hAt :
          dist (splitTangentialNormal x).1 z < cu*R → 0 < x (Fin.last m) →
            x (Fin.last m) ≤ cu*R →
            κU*amp ≤ ‖wkpGradientCLM U ((A0.chart aChart).symm x)‖ := by
        simpa only [(A0.chart aChart).right_inv hxT] using hi hxT hxPhys
      rw [hf,hm hxK]
      exact hAt hTang hxU hHeight
    exact hJoint D W H Sball amp hSK hamp hPhysicalFloor hRefFloorS hCapsS hRefUpperS
  · left
    intro i
    filter_upwards [hDropU i] with x hx he
    exact (hx he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hamp.le)

end WeightedCalderon.CriticalRegularity
