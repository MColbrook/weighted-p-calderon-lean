module
public import FirstLogLargeDatumSourceNormalEnergy
public import HalfspaceCompactStripMeasureDecay
public import HalfspaceBoundaryCutoffRadius

/-! First-log uniform adaptation by Codex AI of the attributed
genuine LARGE-center source NORMAL lower-set recurrence at every nested radius.
Actual radial flat-boundary cutoffs and source-only normal strip energy derive
the normalized q/2 gain, retaining one initial-radius normalization throughout.
No cutoff, reference-annulus, test, energy, recurrence, physical-upper-bound or
small tangent-datum certificate is supplied. Actual weak source rows remain.
This is lower recurrence; initial smallness and closure Holder are separate.
Author: Codex AI; the genuine no-trace Sobolev and
measure comparison assembly is adapted from attributed ActualSourceStripBallDecay.
The reflection in that Sobolev proof is of H1 functions, not a tangent PDE. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_large_datum_source_normal_ball_measure_decay {m : ℕ}
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 aDatum aStrip Dnormal : ℝ) (hp : 1 < p)
    (haDatum : 0 < aDatum) (haStrip : 0 < aStrip) (hDn : 0 < Dnormal)
    :
    ∃ Cscale C : ℝ,0 < Cscale ∧ 0 < C ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ (μ ε L : ℝ) (hμ : 0 < μ),μ ≤ B0 → (hε : 0 < ε) → (hL : 1 ≤ L) →
      ∀ (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      EqOn θ.toFun (fun _ => 1) V →
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalRowSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R0 : ℝ),0 < R0 → R0 ≤ 1/4 → Cscale*R0 ≤ μ →
      let P := joinTangentialNormal (z,0);
      ball P (4*R0) ⊆ K →
      aDatum*μ ≤ ‖smoothTangentDatumField f (Fin.last m) P‖ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (4*R0) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (4*R0) → nativeFluxOwnLoad Q x=0) →
      ∀ lo h k r ρ : ℝ,0 ≤ lo → aStrip*μ ≤ lo → lo ≤ h → h < k → k ≤ Dnormal*μ →
      0 < r → r < ρ → ρ ≤ R0 →
      let N := partialDerivCLM (Fin.last m) (W+H)
      let a0 := ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P r ∩ {x | wkpBaseCoordinateCLM N x < h})
      let e0 := ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P ρ ∩ {x | wkpBaseCoordinateCLM N x < k});
      a0 ≤ (C*(R0/(ρ-r))^2*(μ/(k-h))^2)^(q.toReal/2)*e0^(q.toReal/2) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨D1,D2,hD1,hD2,hCutoff⟩ := exists_actual_flat_cutoff_boundary_budgets (m := m)
  obtain ⟨Cs0,CE,hCs0,hCE,hEnergy⟩ := exists_first_log_uniform_large_datum_source_normal_strip_energy
    E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 aDatum aStrip Dnormal D1 D2
      hp haDatum haStrip hDn hD1.le hD2.le
  obtain ⟨Cs,hCs,hMeasure⟩ := exists_halfspace_compact_lower_strip_measure_decay
    (m := m) hq2 hqtop hq
  let Cscale := max (2*Cs0) 1
  let Cgrad := 2*CE+2*((m+1 : ℕ) : ℝ)*D1^2*Dnormal^2
  let C := 4*Cs^2*Cgrad
  have hCscale : 0 < Cscale := zero_lt_one.trans_le (le_max_right _ _)
  have hC : 0 < C := by dsimp only [C,Cgrad];positivity
  refine ⟨Cscale,C,hCscale,hC,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys z R0 hR hRquarter hscale
    P hBall hLarge hCap hOwn lo h k r ρ hlo hLow hloh hhk hkD hr hrρ hρR N a0 e0
  have hP : P ∈ HalfSpace.boundary (m+1) := by
    change P (Fin.last m)=0
    exact joinTangentialNormal_last (z,0)
  have hscaleE : Cs0*(2*R0) ≤ μ := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_left (2*Cs0) 1) hR.le).trans hscale
    nlinarith only [hh]
  have hRμ : R0 ≤ μ := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_right (2*Cs0) 1) hR.le).trans hscale
    simpa only [one_mul] using hh
  have hR1 : R0 ≤ 1 := by linarith only [hRquarter]
  have hFour : 2*(2*R0)=4*R0 := by ring
  have hBallE : ball P (2*(2*R0)) ⊆ K := by rw [hFour];exact hBall
  have hCapE : ∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ ball P (2*(2*R0)) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ μ := by
    rw [hFour];exact hCap
  obtain ⟨χ,hχ2R,hχone,hχrange,_hχfirst,_hχsecond,_hχflat,_hχL1,_hχDL1⟩ :=
    hCutoff z R0 (2*R0) hR (by linarith)
  obtain ⟨η,hηρ,hone,hηrange,hfirst,hsecond,hflat,_hηL1,_hηDL1⟩ :=
    hCutoff z r ρ hr hrρ
  have hηR : tsupport η.toFun ⊆ ball P R0 := hηρ.trans (ball_subset_ball hρR)
  have hη2R : tsupport η.toFun ⊆ ball P (2*R0) :=
    hηR.trans (ball_subset_ball (by linarith only [hR] : R0 ≤ 2*R0))
  have hηK : tsupport η.toFun ⊆ K :=
    hηR.trans ((ball_subset_ball (by linarith only [hR] : R0 ≤ 4*R0)).trans hBall)
  have hηχ : ∀ x,η.toFun x ≠ 0 → χ.toFun x=1 :=
    fun x hx => hχone x (ball_subset_closedBall (hηR (subset_tsupport η.toFun hx)))
  have hZero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x=1 → nativeFluxOwnLoad Q x=0 := by
    filter_upwards [hOwn] with x hx hχx
    have hχnz : χ.toFun x ≠ 0 := by rw [hχx];norm_num
    exact hx (ball_subset_ball (by linarith only [hR] : 2*R0 ≤ 4*R0)
      (hχ2R (subset_tsupport χ.toFun hχnz)))
  have hgap : 0 < ρ-r := sub_pos.mpr hrρ
  have hgapR : ρ-r ≤ R0 := by linarith
  have hk0 : 0 ≤ k := hlo.trans (hloh.trans hhk.le)
  have hlok : lo ≤ k := hloh.trans hhk.le
  obtain ⟨T,hTrows,hTEnergy⟩ := hEnergy b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH
    J CJ Q S A B GQ GS hsys z (2*R0) (by positivity) (by linarith only [hRquarter])
      hscaleE hBallE hLarge hCapE lo k hlo hk0 hlok hLow hkD η χ χ
        hη2R hχ2R hηrange hχrange hηχ hflat hZero hηχ
          (ρ-r) hgap (hgapR.trans hR1) (hgapR.trans hRμ) hfirst hsecond
  have hT := hTrows.mono (fun x hx hs => (hx (hηK hs)).1)
  have hDT := hTrows.mono (fun x hx he => (hx (hηK (subset_tsupport η.toFun he))).2)
  have hd := hMeasure P hP R0 hR N T lo h k hloh hhk η hηR hT hDT
    CE Dnormal D1 μ (ρ-r) hCE.le hDn.le hD1.le hμ hgap (by linarith only [hkD,hlo])
      hfirst hTEnergy (ball P r) isOpen_ball.measurableSet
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
