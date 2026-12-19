module

public import FirstLogActualSmallDatumNormalPositivityBelow
public import NativeChartPhysicalAmplitude
public import FirstLogWideNativeSourceNormalLargeLowerAlternative

/-! First-log uniform adaptation by Codex AI of the attributed source proof.
 Actual exhaustive SMALL-datum normal alternative at its OWN normal amplitude mu under FIXED wider all-component cap Dcap*mu. The genuine physical chart budget is Cp*Dcap*mu; actual lower positivity is selected below 1/(4*Cp*Dcap). True measured cases combine it with the actual wide normal upper-drop theorem. A separate actual normal cap mu is retained. All constants are fixed before caps/states/amplitudes/radii; no initial measure or collar certificate is assumed. Adapted with attribution from ActualSmallDatumNormalExhaustive, Codex AI. Fixed-ratio proof: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_wide_small_datum_normal_exhaustive_alternative {m : ℕ}
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 H0 Dcap : ℝ) (hp : 1 < p) (hH0 : 0≤H0) (hDcap : 1≤Dcap) :
    ∃ κ kdrop δtan Cscale : ℝ,0<κ ∧ κ<kdrop ∧ kdrop<1 ∧
      0<δtan ∧ 0<Cscale ∧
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
      ∀ χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        χ x=1 → nativeFluxOwnLoad Q x=0) →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),
      0<R → R≤1/2 → R≤μ/Cscale →
      ball (joinTangentialNormal (z,0)) (2*R)⊆K →
      (∀ x∈ball (joinTangentialNormal (z,0)) (2*R),χ x=1) →
      (∀ i : Fin (m+1),i≠Fin.last m →
        ⟪chartGradientMap E (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
          chartGradientMap E (joinTangentialNormal (z,0))
            (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
      ‖smoothTangentDatumField f (Fin.last m) (joinTangentialNormal (z,0))‖≤δtan*μ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (2*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤Dcap*μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (2*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|≤μ) →
      let N := partialDerivCLM (Fin.last m) (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (R/2) → κ*μ≤wkpBaseCoordinateCLM N x) ∨
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (R/2) → wkpBaseCoordinateCLM N x≤kdrop*μ) := by
  classical
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨Cp,hCp,hPhys⟩ := exists_actual_native_chart_physical_amplitude E
    (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt
  have hCppos : 0<Cp := zero_lt_one.trans_le hCp
  have hDpos : 0<Dcap := lt_of_lt_of_le zero_lt_one hDcap
  let Cphys : ℝ := Cp*Dcap
  have hCphys : 0<Cphys := mul_pos hCppos hDpos
  have hCphys1 : 1≤Cphys := by
    have hh : Cp≤Cp*Dcap := by nlinarith only [mul_le_mul_of_nonneg_left hDcap hCppos.le]
    exact hCp.trans hh
  let τ : ℝ := 1/(4*Cphys)
  have hτ : 0<τ := by dsimp only [τ];positivity
  obtain ⟨Cg,κ0,astart,δ0,Cs0,η0,hCg,hκ0,hκa,haτ,hδ0,hδ01,hCs0,hη0,hPositive⟩ :=
    exists_first_log_uniform_small_datum_normal_boundary_positivity_below hq2 hqtop hq
      E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p (Cphys*B0) hp τ hτ
  have hstart : 0<astart := hκ0.trans hκa
  let a : ℝ := astart*Cphys
  let κ : ℝ := κ0*Cphys
  have ha : 0<a := mul_pos hstart hCphys
  have hκ : 0<κ := mul_pos hκ0 hCphys
  have hκa' : κ<a := mul_lt_mul_of_pos_right hκa hCphys
  have haQuarter : a≤1/4 := by
    have hh := mul_le_mul_of_nonneg_right haτ hCphys.le
    have heq : τ*Cphys=1/4 := by dsimp only [τ];field_simp <;> ring
    exact hh.trans_eq heq
  have ha1 : a<1 := haQuarter.trans_lt (by norm_num)
  let β : ℝ := η0*(2 : ℝ)^(m+1)
  have hβ : 0<β := by dsimp only [β];positivity
  obtain ⟨Cs1,kdrop,hCs1,hak,hdrop,hLarge⟩ :=
    exists_first_log_uniform_wide_native_normal_large_lower_set_drop (m := m) hq2 hq
      E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt f hf hfc J0 J1 hJ1
      p B0 H0 a β Dcap hp hH0 hDcap ha ha1 hβ
  let Cscale : ℝ := Cs0+Cs1+2
  let δtan : ℝ := δ0*Cphys/(4*Cg)
  have hCscale : 0<Cscale := by dsimp only [Cscale];positivity
  have hδtan : 0<δtan := by dsimp only [δtan];positivity
  have hCs0le : Cs0≤Cscale := by dsimp only [Cscale];linarith only [hCs1]
  have hCs1le : Cs1≤Cscale := by dsimp only [Cscale];linarith only [hCs0]
  refine ⟨κ,kdrop,δtan,Cscale,hκ,hκa'.trans hak,hdrop,hδtan,hCscale,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hH J CJ Q S A B GQ GS hsys hW hHess χ hzero
    z R hR hRhalf hRadius hballK hχball hOrth hSmall hcap hcapN N
  let P := joinTangentialNormal (z,0)
  let ν : ℝ := Cphys*μ
  have hν : 0<ν := mul_pos hCphys hμ
  have hνB : ν≤Cphys*B0 := mul_le_mul_of_nonneg_left hμB hCphys.le
  have hμν : μ≤ν := by
    have hh := mul_le_mul_of_nonneg_right hCphys1 hμ.le
    simpa only [one_mul] using hh
  have hRmul : R*Cscale≤μ := (le_div_iff₀ hCscale).mp hRadius
  have hRadius0 : R≤ν/Cs0 := (le_div_iff₀ hCs0).mpr
    ((mul_le_mul_of_nonneg_left hCs0le hR.le).trans (hRmul.trans hμν))
  have hRadius1 : R≤μ/Cs1 := (le_div_iff₀ hCs1).mpr
    ((mul_le_mul_of_nonneg_left hCs1le hR.le).trans hRmul)
  have hOwn : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P (2*R) → nativeFluxOwnLoad Q x=0 := by
    filter_upwards [hzero] with x hx he
    exact hx (hχball x he)
  have hPhysical := hPhys (W+H) (ball P (2*R)) (Dcap*μ) hballK (mul_pos hDpos hμ).le hcap
  have hupper : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P R →
      ‖chartGradientMap E x
        ((nativeH1GradientField
          ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ (W+H)).val
            (baseIndex (m+1) 1) x)‖≤ν := by
    filter_upwards [hPhysical] with x hx he
    simpa only [ν,Cphys,mul_assoc] using hx (ball_subset_ball (by linarith : R≤2*R) he)
  have hCenter : ‖smoothTangentDatumField f (Fin.last m) P‖≤δ0*ν/(4*Cg) := by
    exact hSmall.trans_eq (by dsimp only [δtan,ν];ring)
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let Bad := ball P R∩{x | wkpBaseCoordinateCLM N x<astart*ν}
  by_cases hbad : ((2*R)^(m+1))⁻¹*μ0.real Bad≤η0
  · left
    have hpos := hPositive b hb hbc hlog ν ε L hν hνB hε hL θ hθ W H hH J CJ Q S A B GQ GS hsys
      z R hR hRhalf hRadius0 hballK hOrth hCenter hOwn hupper hbad
    filter_upwards [hpos] with x hx he
    have hh := hx he
    change κ*μ≤wkpBaseCoordinateCLM N x
    convert! hh using 1 <;> dsimp only [κ,ν] <;> ring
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
      have hxlevel : wkpBaseCoordinateCLM N x<astart*ν := hx.2
      have hx' : wkpBaseCoordinateCLM N x<a*μ := by
        convert! hxlevel using 1 <;> dsimp only [a,ν] <;> ring
      have hd : wkpBaseCoordinateCLM N x/μ<a := (div_lt_iff₀ hμ).mpr hx'
      exact (by simpa only [one_div,mul_comm,div_eq_mul_inv,mul_one,one_mul] using hd.le)
    have hLowFin : μ0 Low≠(⊤ : ENNReal) :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
    have hmeasure : μ0.real Bad≤μ0.real Low :=
      ENNReal.toReal_mono hLowFin (measure_mono_ae hsubset)
    have hBadLarge : η0*(2*R)^(m+1)<μ0.real Bad := by
      have hh : η0<μ0.real Bad/((2*R)^(m+1)) := by
        simpa only [div_eq_mul_inv,mul_comm] using lt_of_not_ge hbad
      exact (lt_div_iff₀ (by positivity : 0<(2*R)^(m+1))).mp hh
    have hlower : β*R^(m+1)≤μ0.real Low := by
      have heq : β*R^(m+1)=η0*(2*R)^(m+1) := by dsimp only [β];rw [mul_pow];ring
      exact heq.trans_le (hBadLarge.le.trans hmeasure)
    have hDrop := hLarge b hb hbc hlog μ ε L hμ hμB hε hL θ χ W H J CJ Q S A B GQ GS
      hsys.1 hW hH hHess hzero z R 1 hR hRhalf hRadius1 (by norm_num)
      hballK hχball hcap hcapN hlower
    filter_upwards [hDrop,hbase] with x hx hb he
    have hh := mul_le_mul_of_nonneg_left (hx he) hμ.le
    change wkpBaseCoordinateCLM U x=(1/μ)*wkpBaseCoordinateCLM N x at hb
    rw [hb] at hh
    have heq : μ*((1/μ)*wkpBaseCoordinateCLM N x)=wkpBaseCoordinateCLM N x := by
      field_simp
    rw [heq] at hh
    change wkpBaseCoordinateCLM N x≤kdrop*μ
    nlinarith only [hh]

end WeightedCalderon.CriticalRegularity
