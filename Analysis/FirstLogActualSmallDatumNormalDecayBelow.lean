module

public import FirstLogActualSourceStripBallDecay
public import ActualReferenceWindowBelow

/-! First-log uniform adaptation (Codex AI) of the attributed
genuine source small-datum lower recurrence with the terminal level
chosen below ANY fixed positive ceiling. This reuses the full actual
source strip/energy/Sobolev algorithm and the restricted real window;
no desired recurrence is assumed. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_small_datum_normal_ball_decay_below {m : ℕ}
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 : ℝ) (hp : 1 < p) (τ : ℝ) (hτ : 0<τ) :
    ∃ Cg a D0 δ0 Cscale C : ℝ,0 < Cg ∧ 0 < a ∧ a < D0 ∧ 0 < D0 ∧ D0≤τ ∧
      0 < δ0 ∧ δ0 ≤ 1 ∧ 0 < Cscale ∧ 0 < C ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B0 → 0 < ε → 1 ≤ L →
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
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Pfield := nativeH1GradientField D (W+H);
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R0 : ℝ),0 < R0 → R0 ≤ 1/2 → R0 ≤ μ/Cscale →
      ball (joinTangentialNormal (z,0)) (2*R0) ⊆ K →
      (∀ i : Fin (m+1),i ≠ Fin.last m →
        ⟪chartGradientMap E (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
          chartGradientMap E (joinTangentialNormal (z,0))
            (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
      ‖smoothTangentDatumField f (Fin.last m) (joinTangentialNormal (z,0))‖ ≤ δ0*μ/(4*Cg) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball (joinTangentialNormal (z,0)) (2*R0) → nativeFluxOwnLoad Q x=0) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball (joinTangentialNormal (z,0)) R0 →
        ‖chartGradientMap E x (Pfield.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      ∀ lo k r ρ h : ℝ,0 ≤ lo → 0 ≤ k → lo ≤ k → a*μ ≤ lo → k ≤ D0*μ →
      0 < r → r < ρ → ρ ≤ R0 → lo ≤ h → h < k →
      let N := partialDerivCLM (Fin.last m) (W+H)
      let a0 := ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball (joinTangentialNormal (z,0)) r ∩ {x | wkpBaseCoordinateCLM N x < h})
      let e0 := ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball (joinTangentialNormal (z,0)) ρ ∩ {x | wkpBaseCoordinateCLM N x < k});
      a0 ≤ (C*(R0/(ρ-r))^2*(μ/(k-h))^2)^(q.toReal/2)*e0^(q.toReal/2) := by
  obtain ⟨Cg,c,D0,Cwin,hCg,hc,hD0,hD0τ,hCwin,_hCD,hWindow⟩ :=
    exists_actual_normal_reference_window_geometry_below E hE hEi K hK hKt f hf B0 τ hτ
  let a := D0/8
  have ha : 0 < a := by dsimp only [a];positivity
  let δ0 := min 1 (a*c/2)
  have hδ0 : 0 < δ0 := lt_min zero_lt_one (by positivity)
  have hδ01 : δ0 ≤ 1 := min_le_left _ _
  have hδsmall : δ0 ≤ a*c/2 := min_le_right _ _
  let Cscale := 2*(1+Cwin)/δ0
  have hCscale : 0 < Cscale := by dsimp only [Cscale];positivity
  have hCscale1 : 1 ≤ Cscale := by
    apply (le_div_iff₀ hδ0).2
    nlinarith only [hδ01,hCwin]
  obtain ⟨C,hC,hDecay⟩ := exists_first_log_uniform_source_normal_strip_ball_measure_decay
    hq2 hqtop hq E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1
    p B0 a c Cg D0 hp ha hc hCg hD0
  obtain ⟨_D1,_D2,_hD1,_hD2,hCutoff⟩ := exists_actual_flat_cutoff_boundary_budgets (m := m)
  refine ⟨Cg,a,D0,δ0,Cscale,C,hCg,ha,by dsimp only [a];linarith,hD0,hD0τ,hδ0,hδ01,hCscale,hC,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hH J CJ Q S A B GQ GS hsys D Pfield
    z R0 hR0 hRhalf hRadius hballK hOrth hSmall hOwn hupper
    lo k r ρ h hlo hk hlok hLow hkD hr hrρ hρR hloh hhk N a0 e0
  let P := joinTangentialNormal (z,0)
  have hPball : P ∈ ball P (2*R0) := by
    simp only [mem_ball,dist_self]
    positivity
  have hPK : P ∈ K := hballK hPball
  obtain ⟨hMP,hNormal,hWin⟩ := hWindow P hPK
  have hR01 : R0 ≤ 1 := by linarith
  have hR0μ : R0 ≤ μ := hRadius.trans ((div_le_self hμ.le hCscale1))
  have hRadMul : R0*Cscale ≤ μ := (le_div_iff₀ hCscale).mp hRadius
  have hRadDelta : 2*R0*(1+Cwin) ≤ δ0*μ := by
    have hh := mul_le_mul_of_nonneg_left hRadMul hδ0.le
    dsimp only [Cscale] at hh
    have he : δ0*(R0*(2*(1+Cwin)/δ0))=2*R0*(1+Cwin) := by field_simp <;> ring
    rw [he] at hh
    exact hh
  have hRadiusWin : 2*R0 ≤ δ0*μ/Cwin := by
    apply (le_div_iff₀ hCwin).2
    nlinarith only [hRadDelta,hR0]
  obtain ⟨χ,hχsupp,hχone,hχrange,_hχfirst,_hχsecond,_hχflat,_hχL1,_hχDL1⟩ :=
    hCutoff z R0 (2*R0) hR0 (by linarith)
  have hχball : ∀ x ∈ ball P R0,χ.toFun x=1 :=
    fun x hx => hχone x (ball_subset_closedBall hx)
  have hZero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x=1 → nativeFluxOwnLoad Q x=0 := by
    filter_upwards [hOwn] with x hx hχx
    apply hx
    apply hχsupp
    exact subset_tsupport χ.toFun (by change χ.toFun x ≠ 0;rw [hχx];norm_num)
  have hGeometry :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
        x ∈ K ∧ ‖chartGradientMap E x‖ ≤ Cg ∧
        ‖smoothTangentDatumField f (Fin.last m) x‖ ≤ δ0*μ/(2*Cg) ∧
        ‖chartGradientMap E x-chartGradientMap E P‖ ≤ δ0/(2*D0) ∧
        ‖chartGradientMap E x (smoothTangentDatumField f (Fin.last m) x+
          lo • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ ∧
        ‖chartGradientMap E x (smoothTangentDatumField f (Fin.last m) x+
          k • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ := by
    apply Filter.Eventually.of_forall
    intro x hχx
    have hxball := hχsupp (subset_tsupport χ.toFun hχx)
    have hxK := hballK hxball
    exact ⟨hxK,hWin μ δ0 (2*R0) hμ hμB hδ0.le hδ01 (by positivity)
      (by linarith) hRadiusWin hSmall x hxK (mem_ball.mp hxball).le lo k hlo hlok hkD⟩
  exact hDecay b hb hbc hlog μ ε L δ0 hμ hμB hε hL hδ0.le hδ01 hδsmall
    (chartGradientMap E P) hMP hNormal hOrth lo k hlo hk hlok hLow hkD
    θ hθ W H hH J CJ Q S A B GQ GS hsys χ χ hχrange hZero hGeometry
    z R0 hR0 hR01 hR0μ (fun x hx => hballK (ball_subset_ball (by linarith) hx))
    hχball hχball hupper r ρ h hr hrρ hρR hloh hhk

end WeightedCalderon.CriticalRegularity
