module

public import FirstLogActualSourceStripMeasureDecay
public import HalfspaceBoundaryCutoffRadius

/-! First-log uniform adaptation (Codex AI) of the attributed
actual source lower-set recurrence on every nested boundary half-ball.
Genuine radial flat-boundary cutoffs supply their first/second budgets and
zero inward derivative; none is assumed. The source Caccioppoli and true
no-trace Sobolev/plateau argument discharge all energy/measure estimates.
The same R0 normalization is used at every nested radius. ONE C precedes
all caps, amplitudes, states and radii; no recurrence is supplied.
The explicit actual source geometry/upper band/core remain as displayed.
No infinite alternative or original boundary closure is inferred.
Codex AI; attribution in the actual source imports.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_normal_strip_ball_measure_decay {m : ℕ}
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a c Cg D0 : ℝ) (hp : 1 < p)
    (ha : 0 < a) (hc : 0 < c) (hCg : 0 < Cg) (hD0 : 0 < D0)
    :
    ∃ C : ℝ,0 < C ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ (μ ε L δ : ℝ) (hμ : 0 < μ) (hμB : μ ≤ B0) (hε : 0 < ε) (hL : 1 ≤ L),
      0 ≤ δ → δ ≤ 1 → δ ≤ a*c/2 →
      ∀ (A0 : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1))),
      ‖A0‖ ≤ Cg → c ≤ ‖A0 (EuclideanSpace.single (Fin.last m) 1)‖ →
      (∀ i : Fin (m+1),i ≠ Fin.last m →
        ⟪A0 (EuclideanSpace.single i 1),A0 (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
      ∀ (lo k : ℝ) (hlo : 0 ≤ lo) (hk : 0 ≤ k) (hlok : lo ≤ k),a*μ ≤ lo → k ≤ D0*μ →
      ∀ (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      EqOn (fun x => θ x) (fun _ => 1) V →
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalRowSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ (χ χsource : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      (∀ x,0 ≤ χ.toFun x ∧ χ.toFun x ≤ 1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        χsource.toFun x=1 → nativeFluxOwnLoad Q x=0) →
      let rdatum := smoothTangentDatumField f (Fin.last m);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
        x ∈ K ∧ ‖chartGradientMap E x‖ ≤ Cg ∧
        ‖rdatum x‖ ≤ δ*μ/(2*Cg) ∧ ‖chartGradientMap E x-A0‖ ≤ δ/(2*D0) ∧
        ‖chartGradientMap E x (rdatum x+lo • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ ∧
        ‖chartGradientMap E x (rdatum x+k • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Pfield := nativeH1GradientField D (W+H);
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R0 : ℝ),0 < R0 → R0 ≤ 1 → R0 ≤ μ →
      ball (joinTangentialNormal (z,0)) R0 ⊆ K →
      (∀ x ∈ ball (joinTangentialNormal (z,0)) R0,χ.toFun x=1) →
      (∀ x ∈ ball (joinTangentialNormal (z,0)) R0,χsource.toFun x=1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball (joinTangentialNormal (z,0)) R0 →
        ‖chartGradientMap E x (Pfield.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      ∀ r ρ h : ℝ,0 < r → r < ρ → ρ ≤ R0 → lo ≤ h → h < k →
      let N := partialDerivCLM (Fin.last m) (W+H)
      let a0 := ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball (joinTangentialNormal (z,0)) r ∩ {x | wkpBaseCoordinateCLM N x < h})
      let e0 := ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball (joinTangentialNormal (z,0)) ρ ∩ {x | wkpBaseCoordinateCLM N x < k});
      a0 ≤ (C*(R0/(ρ-r))^2*(μ/(k-h))^2)^(q.toReal/2)*e0^(q.toReal/2) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨D1,D2,hD1,hD2,hCutoff⟩ := exists_actual_flat_cutoff_boundary_budgets (m := m)
  obtain ⟨C0,Cs,hC0,hCs,hSource⟩ := exists_first_log_uniform_source_normal_strip_measure_decay
    (m := m) hq2 hqtop hq E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1
    p B0 a c Cg D0 D1 D2 hp ha hc hCg hD0 hD1.le hD2.le
  let Cgrad := 2*C0+2*((m+1 : ℕ) : ℝ)*D1^2*D0^2
  let C := 4*Cs^2*Cgrad
  have hC : 0 < C := by dsimp only [C,Cgrad];positivity
  refine ⟨C,hC,?_⟩
  intro b hb hbc hlog μ ε L δ hμ hμB hε hL hδ hδ1 hδsmall A0 hA0 hnormal hOrth lo k hlo hk hlok hLow hkD
    θ hθ W H hH J CJ Q S A B GQ GS hsys χ χsource hχrange hZero
    rdatum hgeo D Pfield z R0 hR0 hR01 hR0μ hballK hχball hχsourceball hupper
    r ρ h hr hrρ hρR hloh hhk N a0 e0
  let P := joinTangentialNormal (z,0)
  have hP : P ∈ HalfSpace.boundary (m+1) := by
    change P (Fin.last m)=0
    exact joinTangentialNormal_last (z,0)
  obtain ⟨η,hηρ,hone,hηrange,hfirst,hsecond,hflat,_hL1,_hDL1⟩ :=
    hCutoff z r ρ hr hrρ
  have hηR : tsupport η.toFun ⊆ ball P R0 := hηρ.trans (ball_subset_ball hρR)
  have hηK : tsupport η.toFun ⊆ K := hηR.trans hballK
  have hηχ : ∀ x,η.toFun x ≠ 0 → χ.toFun x=1 :=
    fun x hx => hχball x (hηR (subset_tsupport η.toFun hx))
  have hηχsource : ∀ x,η.toFun x ≠ 0 → χsource.toFun x=1 :=
    fun x hx => hχsourceball x (hηR (subset_tsupport η.toFun hx))
  have hupperη := hupper.mono (fun x hx hy => hx (hηR hy))
  have hgap : 0 < ρ-r := sub_pos.mpr hrρ
  have hgapR : ρ-r ≤ R0 := by linarith
  have hd := hSource b hb hbc hlog μ ε L δ hμ hμB hε hL hδ hδ1 hδsmall A0 hA0 hnormal hOrth
    lo k hlo hk hlok hLow hkD θ hθ W H hH J CJ Q S A B GQ GS hsys
    η χ χsource hηK hηrange hχrange hηχ hflat hZero hηχsource hgeo hupperη
    (ρ-r) hgap (hgapR.trans hR01) (hgapR.trans hR0μ) hfirst hsecond
    P hP R0 hR0 hηR h hloh hhk (ball P r) isOpen_ball.measurableSet
    (fun x hx => hone x (ball_subset_closedBall hx))
  let eη := ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
    (nativeCompactLowerSet N k η)
  have hPref : Cs^2*(2*R0)^2*Cgrad*μ^2/(ρ-r)^2/(k-h)^2=
      C*(R0/(ρ-r))^2*(μ/(k-h))^2 := by
    dsimp only [C]
    field_simp <;> ring
  have hd' : a0 ≤ (C*(R0/(ρ-r))^2*(μ/(k-h))^2)^(q.toReal/2)*eη^(q.toReal/2) := by
    change a0 ≤ (Cs^2*(2*R0)^2*Cgrad*μ^2/(ρ-r)^2/(k-h)^2)^(q.toReal/2)*eη^(q.toReal/2) at hd
    rw [hPref] at hd
    exact hd
  have hSub : nativeCompactLowerSet N k η ⊆
      ball P ρ ∩ {x | wkpBaseCoordinateCLM N x < k} := fun x hx => ⟨hηρ hx.1,hx.2⟩
  have hBall : domainMeasure (m+1) (HalfSpace.upper (m+1))
      (ball P ρ ∩ {x | wkpBaseCoordinateCLM N x < k}) ≠ (⊤ : ENNReal) :=
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono inter_subset_left)
  have hReal : (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (nativeCompactLowerSet N k η) ≤
      (domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P ρ ∩ {x | wkpBaseCoordinateCLM N x < k}) :=
    ENNReal.toReal_mono hBall (measure_mono hSub)
  have he : eη ≤ e0 := mul_le_mul_of_nonneg_left hReal (by positivity)
  have hePower := Real.rpow_le_rpow (by dsimp only [eη];positivity) he
    (by positivity : 0 ≤ q.toReal/2)
  exact hd'.trans (mul_le_mul_of_nonneg_left hePower (Real.rpow_nonneg (by positivity) _))

end WeightedCalderon.CriticalRegularity
