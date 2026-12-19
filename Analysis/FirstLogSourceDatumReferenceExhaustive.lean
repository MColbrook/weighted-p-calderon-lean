module

public import FirstLogSourceSmallDatumAllComponentAlternative
public import LargeDatumReferenceRange

/-! First-log uniform family (Codex AI), constants before EVERY b and only physical Omega first jets. Adapted with attribution from the actual source alternative at EVERY small radius, without a
small/large tangential center certificate. The same source chart graph either
has small amplitude at the forcing scale, has a genuine normal-component lower
collar, has strict maximum-component contraction, OR its actual normal-reference
field has a uniform positive annular range. The last conclusion concerns the
REFERENCE field, not the unknown full gradient. It is derived from true
tangential trace-to-center comparison and the real compact datum jet budget.
The original weak PDE/global cap, actual alignment and local component caps
remain explicit. No original closure or large-branch positivity is inferred.
Codex AI; reuse attributed actual source/native range. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_exhaustive_reference_range_alternative {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q≠(⊤ : ENNReal))
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A0.N) (hE : ContDiff ℝ ∞ (fun x => A0.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart a).symm y))
    (p : ℝ) (hp : 1<p) (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf0 : ContDiff ℝ ∞ f0) (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (N : ℝ) (hN : 0≤N)
    (ξ η χ θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun ⊆ (A0.chart a).target)
    (hξbound : ∀ y ∈ HalfSpace.upper (m+1),|ξ.toFun y|≤1)
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ (A0.chart a).target) (hV : IsOpen V) (hKV : K ⊆ V)
    (hχK : tsupport χ.toFun ⊆ K)
    (hξcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1)
    (hηcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1)
    (hθcore : EqOn (fun y => θ y) (fun _ => 1) V) :
    let f := fun y => η y*f0 ((A0.chart a).symm y)
    let H := nativeChartDatumH2 (A0.chart a) hEi f0 hf0 η
    ∃ Bamp κ κref kdrop δtan Cscale r0 : ℝ,
      0 < Bamp ∧ 0 < κ ∧ 0 < κref ∧ κ < kdrop ∧ kdrop < 1 ∧
      0 < δtan ∧ 0 < Cscale ∧ 0 < r0 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0 < ε → 1 ≤ L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      ((wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0) →
      ∀ (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω)),
      (∀ v : H10SpaceOn (m+1) Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure (m+1) Ω)=0) →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖ ≤ N) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
        lowerOrderCLM (by omega : 1 ≤ 2) W ∈ wkp0SubmoduleOn ∧
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
            (A0.chart_contDiff a) (A0.chart_symm_contDiff a) (A0.chart_target_bounded a)
            (A0.chart_mem_iff_upper a) ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
              WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W+H)) x‖ ≤ Bamp) ∧
        ∀ μ : ℝ,0 < μ → μ ≤ Bamp →
        ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),0 < R → R ≤ r0 →
        ball (joinTangentialNormal (z,0)) (2*R) ⊆ K →
        (∀ x ∈ ball (joinTangentialNormal (z,0)) (2*R),χ x=1) →
        (∀ i : Fin (m+1),i ≠ Fin.last m →
          ⟪chartGradientMap (A0.chart a) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
            chartGradientMap (A0.chart a) (joinTangentialNormal (z,0))
              (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
        (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball (joinTangentialNormal (z,0)) (2*R) →
            |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ μ) →
        (μ ≤ Cscale*R) ∨
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball (joinTangentialNormal (z,0)) (R/2) →
            κ*μ ≤ |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|) ∨
        (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball (joinTangentialNormal (z,0)) (R/2) →
            |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ kdrop*μ) ∨
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball (joinTangentialNormal (z,0)) (R/2) →
            κref*μ ≤ ‖(nativeH1NormalReferenceField
              (⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ : Opens (EuclideanSpace ℝ (Fin (m+1))))
              W H (Fin.last m)).val (baseIndex (m+1) 1) x‖ ∧
            ‖(nativeH1NormalReferenceField
              (⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ : Opens (EuclideanSpace ℝ (Fin (m+1))))
              W H (Fin.last m)).val (baseIndex (m+1) 1) x‖ ≤
                (2*Real.sqrt ((m+1 : ℕ) : ℝ))*μ) := by
  classical
  intro f H
  obtain ⟨Bamp,κ,kdrop,δtan,C0,r00,hBamp,hκ,hκdrop,hkdrop,hδtan,hC0,hr00,hSource⟩ :=
    exists_first_log_uniform_weighted_source_small_datum_all_component_alternative
      hq2 hqtop hq A0 hΩb a hE hEi p hp f0 hf0 J0 J1 hJ1 N hN
      ξ η χ θ hξtarget hξbound K V hK hKt hV hKV hχK hξcore hηcore hθcore
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  obtain ⟨κref,Cr,hκref,hCr,hRef⟩ :=
    exists_actual_large_datum_native_reference_annulus f hf K hK δtan hδtan
  let Cscale : ℝ := max C0 Cr
  have hCscale : 0 < Cscale := hC0.trans_le (le_max_left _ _)
  let r0 : ℝ := min r00 (1/2)
  have hr0 : 0 < r0 := lt_min hr00 (by norm_num)
  refine ⟨Bamp,κ,κref,kdrop,δtan,Cscale,r0,
    hBamp,hκ,hκref,hκdrop,hkdrop,hδtan,hCscale,hr0,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  obtain ⟨W,hWtrace,hWbase,hRange,hAlt⟩ := hSource b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  refine ⟨W,hWtrace,hWbase,hRange,?_⟩
  intro μ hμ hμB z R hR hRr0 hBall hχBall hOrth hLocal
  let P := joinTangentialNormal (z,0)
  have hR00 : R ≤ r00 := hRr0.trans (min_le_left _ _)
  by_cases hSmall : ‖smoothTangentDatumField f (Fin.last m) P‖ ≤ δtan*μ
  · by_cases hScale : μ≤Cscale*R
    · exact Or.inl hScale
    have hRadius0 : R≤μ/C0 := (le_div_iff₀ hC0).mpr (by
      have hh := (mul_le_mul_of_nonneg_right (le_max_left C0 Cr) hR.le).trans
        (lt_of_not_ge hScale).le
      nlinarith only [hh])
    rcases hAlt μ hμ hμB z R hR hR00 hRadius0 hBall hχBall hOrth hSmall hLocal with
      hNormal | hDrop
    · exact Or.inr (Or.inl hNormal)
    · exact Or.inr (Or.inr (Or.inl hDrop))
  · by_cases hScale : μ ≤ Cscale*R
    · exact Or.inl hScale
    · right
      right
      right
      have hPK : P ∈ K := hBall (mem_ball_self (by positivity : 0 < 2*R))
      have hLarge : δtan*μ ≤ ‖smoothTangentDatumField f (Fin.last m) P‖ :=
        (lt_of_not_ge hSmall).le
      have hRadius : Cr*R ≤ μ :=
        (mul_le_mul_of_nonneg_right (le_max_right C0 Cr) hR.le).trans
          (le_of_lt (lt_of_not_ge hScale))
      have hRhalf : R ≤ 1/2 := hRr0.trans (min_le_right _ _)
      have hHbase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
          EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f :=
        nativeChartDatumH2_base_ae (A0.chart a) hEi f0 hf0 η
      have hAnn := hRef W H hWtrace hHbase μ hμ z R hR hRhalf hRadius hPK hLarge hLocal
      filter_upwards [hAnn] with x hx hy
      exact hx (ball_subset_ball (by linarith only [hR] : R/2 ≤ R) hy)

end WeightedCalderon.CriticalRegularity
