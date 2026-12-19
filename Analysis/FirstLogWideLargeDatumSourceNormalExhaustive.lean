module
public import FirstLogWideLargeDatumSourceNormalPositivity
public import FirstLogWideNativeSourceNormalLargeLowerAlternative
public import HalfspaceBoundaryCutoffRadius

/-! First-log uniform adaptation by Codex AI; constants before EVERY b, only actual source-domain first-log budgets. Attributed original proof retained.
 Actual exhaustive LARGE-datum NORMAL alternative at its OWN normal amplitude under fixed wider component cap Dcap*mu. Literal lower-set measured cases combine actual rescaled conditional positivity and the derived native wide-cap upper drop. No initial small set, reference annulus or collar certificate is supplied. The separate actual normal cap mu is retained and constants precede every cap/state/amplitude/radius. Codex AI; adapted with attribution from LargeDatumSourceNormalExhaustive and the genuine accepted imported iteration. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_wide_large_datum_normal_exhaustive_alternative {m : ℕ}
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 H0 aDatum Dcap : ℝ) (hp : 1 < p) (hH0 : 0≤H0)
    (haDatum : 0 < aDatum) (hDcap : 1≤Dcap) :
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
      aDatum*μ ≤ ‖smoothTangentDatumField f (Fin.last m) (joinTangentialNormal (z,0))‖ →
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
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨κ,astart,Cs0,η0,hκ,hκa,haQuarter,hCs0,hη0,hPositive⟩ :=
    exists_first_log_uniform_wide_large_datum_source_normal_boundary_positivity hq2 hqtop hq
      E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 aDatum (1/4) Dcap hp hDcap haDatum (by norm_num)
  have ha : 0 < astart := hκ.trans hκa
  have ha1 : astart < 1 := haQuarter.trans (by norm_num)
  let a := astart
  let β : ℝ := η0*(2 : ℝ)^(m+1)
  have hβ : 0 < β := by dsimp only [β];positivity
  obtain ⟨Cs1,kdrop,hCs1,hak,hdrop,hDropLarge⟩ :=
    exists_first_log_uniform_wide_native_normal_large_lower_set_drop (m := m) hq2 hq
      E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt f hf hfc J0 J1 hJ1
        p B0 H0 a β Dcap hp hH0 hDcap ha ha1 hβ
  let Cscale := Cs0+Cs1+2
  have hCscale : 0 < Cscale := by dsimp only [Cscale];positivity
  have hCs0le : Cs0 ≤ Cscale := by dsimp only [Cscale];linarith only [hCs1]
  have hCs1le : Cs1 ≤ Cscale := by dsimp only [Cscale];linarith only [hCs0]
  refine ⟨κ,kdrop,Cscale,hκ,hκa.trans hak,hdrop,hCscale,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hH J CJ Q S A B GQ GS hsys hW hHess
    z R hR hRquarter hRadius hBall hDatumLarge hcap hcapN hOwn N
  let P := joinTangentialNormal (z,0)
  have hRmul : R*Cscale ≤ μ := (le_div_iff₀ hCscale).mp hRadius
  have hScale0 : Cs0*R ≤ μ := by
    have hh := (mul_le_mul_of_nonneg_left hCs0le hR.le).trans hRmul
    nlinarith only [hh]
  have hRadius1 : R ≤ μ/Cs1 := (le_div_iff₀ hCs1).mpr
    ((mul_le_mul_of_nonneg_left hCs1le hR.le).trans hRmul)
  have hBall2 : ball P (2*R) ⊆ K :=
    (ball_subset_ball (by linarith only [hR] : 2*R ≤ 4*R)).trans hBall
  have hcap2 (i : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ ball P (2*R) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ Dcap*μ :=
    (hcap i).mono (fun x hx he => hx (ball_subset_ball (by linarith only [hR] : 2*R ≤ 4*R) he))
  have hcapN2 : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P (2*R) → |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|≤μ :=
    hcapN.mono (fun x hx he => hx (ball_subset_ball (by linarith only [hR] : 2*R≤4*R) he))
  obtain ⟨D1,D2,hD1,hD2,hCutoff⟩ := exists_actual_flat_cutoff_boundary_budgets (m := m)
  obtain ⟨χ,hχ4R,hχone,_hχrange,_hχfirst,_hχsecond,_hχflat,_hχL1,_hχDL1⟩ :=
    hCutoff z (2*R) (4*R) (by positivity) (by linarith)
  have hχball : ∀ x ∈ ball P (2*R),χ.toFun x=1 :=
    fun x hx => hχone x (ball_subset_closedBall hx)
  have hzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x=1 → nativeFluxOwnLoad Q x=0 := by
    filter_upwards [hOwn] with x hx hχx
    have hn : χ.toFun x ≠ 0 := by rw [hχx];norm_num
    exact hx (hχ4R (subset_tsupport χ.toFun hn))
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let Bad := ball P R∩{x | wkpBaseCoordinateCLM N x<astart*μ}
  by_cases hbad : ((2*R)^(m+1))⁻¹*μ0.real Bad≤η0
  · left
    exact hPositive b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys
      z R hR hRquarter hScale0 hBall hDatumLarge hcap hOwn hbad
  · right
    let U := (1/μ) • N
    have hbase := native_state_smul_base_ae N (1/μ)
    let Low := ball P R∩{x | wkpBaseCoordinateCLM U x≤a}
    have hsubset : ∀ᵐ x ∂μ0,x∈Bad → x∈Low := by
      filter_upwards [hbase] with x hb hx
      refine ⟨hx.1,?_⟩
      change wkpBaseCoordinateCLM U x≤a
      change wkpBaseCoordinateCLM U x=(1/μ)*wkpBaseCoordinateCLM N x at hb
      rw [hb]
      have hxlevel : wkpBaseCoordinateCLM N x<astart*μ := hx.2
      have hd : wkpBaseCoordinateCLM N x/μ<a := (div_lt_iff₀ hμ).mpr hxlevel
      exact (by simpa only [one_div,mul_comm,div_eq_mul_inv,mul_one,one_mul] using hd.le)
    have hLowFin : μ0 Low≠(⊤ : ENNReal) :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
    have hmeasure : μ0.real Bad≤μ0.real Low :=
      ENNReal.toReal_mono hLowFin (measure_mono_ae hsubset)
    have hBadLarge : η0*(2*R)^(m+1)<μ0.real Bad := by
      have hh : η0<μ0.real Bad/((2*R)^(m+1)) := by
        simpa only [div_eq_mul_inv,mul_comm] using lt_of_not_ge hbad
      exact (lt_div_iff₀ (by positivity : 0 < (2*R)^(m+1))).mp hh
    have hlower : β*R^(m+1)≤μ0.real Low := by
      have heq : β*R^(m+1)=η0*(2*R)^(m+1) := by dsimp only [β];rw [mul_pow];ring
      exact heq.trans_le (hBadLarge.le.trans hmeasure)
    have hDrop := hDropLarge b hb hbc hlog μ ε L hμ hμB hε hL θ χ W H J CJ Q S A B GQ GS
      hsys.1 hW hH hHess hzero z R 1 hR (by linarith only [hRquarter]) hRadius1
        (by norm_num) hBall2 hχball hcap2 hcapN2 hlower
    filter_upwards [hDrop,hbase] with x hx hb he
    have hh := mul_le_mul_of_nonneg_left (hx he) hμ.le
    change wkpBaseCoordinateCLM U x=(1/μ)*wkpBaseCoordinateCLM N x at hb
    rw [hb] at hh
    have heq : μ*((1/μ)*wkpBaseCoordinateCLM N x)=wkpBaseCoordinateCLM N x := by field_simp
    rw [heq] at hh
    change wkpBaseCoordinateCLM N x≤kdrop*μ
    nlinarith only [hh]

end WeightedCalderon.CriticalRegularity
