module
public import FirstLogWideLargeDatumSourceNormalExhaustive
public import FirstLogWideSmallDatumNormalExhaustive
public import FirstLogWideNativeSourceNormalLargeLowerAlternative
public import HalfspaceBoundaryCutoffRadius

/-! First-log uniform adaptation by Codex AI; constants precede EVERY b and only actual-upper source first-log budgets enter. Original measured-case proof attributed below.
 Actual ALL-center positive-normal alternative at its OWN normal amplitude under FIXED wider all-component cap. Genuine small/large center branches refer to the SAME H2 W/H and full source rows; actual datum comparison removes center-magnitude restrictions. Actual normal/tangent center alignment is retained for the small branch. No measure, annulus, recurrence or collar certificate is supplied. Codex AI; reused measured-case and finite cutoff constructions with attribution to the imported actual source proofs. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_wide_universal_normal_exhaustive_alternative {m : ℕ}
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 H0 Dcap : ℝ) (hp : 1 < p) (hH0 : 0≤H0)
    (hDcap : 1≤Dcap) :
    ∃ κ kdrop Cscale : ℝ,0<κ ∧ κ<kdrop ∧ kdrop<1 ∧ 0<Cscale ∧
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
      lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
      (∀ l j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        |nativeTangentDatumRow H (Fin.last m) l j x|≤H0) →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),
      0<R → R≤1/4 → R≤μ/Cscale →
      ball (joinTangentialNormal (z,0)) (4*R)⊆K →
      (∀ i : Fin (m+1),i≠Fin.last m →
        ⟪chartGradientMap E (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
          chartGradientMap E (joinTangentialNormal (z,0))
            (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (4*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤Dcap*μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (4*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|≤μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball (joinTangentialNormal (z,0)) (4*R) → nativeFluxOwnLoad Q x=0) →
      let N := partialDerivCLM (Fin.last m) (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (R/2) → κ*μ≤wkpBaseCoordinateCLM N x) ∨
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (R/2) → wkpBaseCoordinateCLM N x≤kdrop*μ) := by
  classical
  obtain ⟨κs,ds,δtan,Css,hκs,hκsds,hds,hδtan,hCss,hSmallSource⟩ :=
    exists_first_log_uniform_wide_small_datum_normal_exhaustive_alternative hq2 hqtop hq
      E hE hEi K V hK hKt hV hKV f hf hfc J0 J1 hJ1 p B0 H0 Dcap hp hH0 hDcap
  obtain ⟨κl,dl,Csl,hκl,hκldl,hdl,hCsl,hLargeSource⟩ :=
    exists_first_log_uniform_wide_large_datum_normal_exhaustive_alternative hq2 hqtop hq
      E hE hEi K V hK hKt hV hKV f hf hfc J0 J1 hJ1 p B0 H0 δtan Dcap
        hp hH0 hδtan hDcap
  let κ : ℝ := min κs κl
  let kdrop : ℝ := max ds dl
  let Cscale : ℝ := Css+Csl+2
  have hκ : 0<κ := lt_min hκs hκl
  have hκd : κ<kdrop := (lt_of_le_of_lt (min_le_left _ _) hκsds).trans_le (le_max_left _ _)
  have hdrop : kdrop<1 := max_lt hds hdl
  have hCscale : 0<Cscale := by dsimp only [Cscale];positivity
  have hCssle : Css≤Cscale := by dsimp only [Cscale];linarith only [hCsl]
  have hCslle : Csl≤Cscale := by dsimp only [Cscale];linarith only [hCss]
  refine ⟨κ,kdrop,Cscale,hκ,hκd,hdrop,hCscale,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hH J CJ Q S A B GQ GS hsys hW hHess
    z R hR hRquarter hRadius hBall hOrth hcap hcapN hOwn N
  let P := joinTangentialNormal (z,0)
  have hRmul : R*Cscale≤μ := (le_div_iff₀ hCscale).mp hRadius
  have hRadiusS : R≤μ/Css := (le_div_iff₀ hCss).mpr
    ((mul_le_mul_of_nonneg_left hCssle hR.le).trans hRmul)
  have hRadiusL : R≤μ/Csl := (le_div_iff₀ hCsl).mpr
    ((mul_le_mul_of_nonneg_left hCslle hR.le).trans hRmul)
  have hBall2 : ball P (2*R)⊆K :=
    (ball_subset_ball (by linarith only [hR] : 2*R≤4*R)).trans hBall
  have hcap2 (i : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P (2*R) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤Dcap*μ :=
    (hcap i).mono (fun x hx he => hx (ball_subset_ball (by linarith only [hR] : 2*R≤4*R) he))
  have hcapN2 : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P (2*R) → |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|≤μ :=
    hcapN.mono (fun x hx he => hx (ball_subset_ball (by linarith only [hR] : 2*R≤4*R) he))
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨D1,D2,hD1,hD2,hCutoff⟩ := exists_actual_flat_cutoff_boundary_budgets (m := m)
  obtain ⟨χ,hχ4R,hχone,_hχrange,_hχfirst,_hχsecond,_hχflat,_hχL1,_hχDL1⟩ :=
    hCutoff z (2*R) (4*R) (by positivity) (by linarith)
  have hχball : ∀ x∈ball P (2*R),χ.toFun x=1 :=
    fun x hx => hχone x (ball_subset_closedBall hx)
  have hzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x=1 → nativeFluxOwnLoad Q x=0 := by
    filter_upwards [hOwn] with x hx hχx
    have hn : χ.toFun x≠0 := by rw [hχx];norm_num
    exact hx (hχ4R (subset_tsupport χ.toFun hn))
  by_cases hSmall : ‖smoothTangentDatumField f (Fin.last m) P‖≤δtan*μ
  · have hs := hSmallSource b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hH J CJ Q S A B GQ GS hsys
      hW hHess χ hzero z R hR (by linarith only [hRquarter]) hRadiusS hBall2 hχball
        hOrth hSmall hcap2 hcapN2
    rcases hs with hPos | hDrop
    · left
      filter_upwards [hPos] with x hx he
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hμ.le).trans (hx he)
    · right
      filter_upwards [hDrop] with x hx he
      exact (hx he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le)
  · have hLarge : δtan*μ≤‖smoothTangentDatumField f (Fin.last m) P‖ :=
      le_of_lt (lt_of_not_ge hSmall)
    have hl := hLargeSource b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hH J CJ Q S A B GQ GS hsys
      hW hHess z R hR hRquarter hRadiusL hBall hLarge hcap hcapN hOwn
    rcases hl with hPos | hDrop
    · left
      filter_upwards [hPos] with x hx he
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le).trans (hx he)
    · right
      filter_upwards [hDrop] with x hx he
      exact (hx he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ.le)

end WeightedCalderon.CriticalRegularity
