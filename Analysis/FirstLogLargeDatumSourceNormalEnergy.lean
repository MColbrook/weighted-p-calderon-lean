module
public import FirstLogWideReferenceSourceNormalCaccioppoli
public import LargeDatumSourceParameterReference
public import NativeChartPhysicalAmplitude

/-! First-log uniform adaptation by Codex AI of the attributed
genuine LARGE-center-datum normal lower-strip energy from actual source data.
Actual component caps construct the physical amplitude, and the true H2 trace
constructs the full-parameter reference annulus. The actual wide normal energy
then applies to the SAME W/H and SAME constructed strip. No reference annulus,
primitive budget, physical upper bound, center alignment or small tangent datum
is an input. Constants precede all original caps, amplitudes, states and radii.
All p>1 are preserved, including p=n and both exponent regimes.
This proves lower-strip energy, not initial lower-set smallness or closure C1alpha.
Author: Codex AI; actual source, chart, native strip
and energy proofs reused with attribution from the imported modules. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_large_datum_source_normal_strip_energy {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 aDatum aStrip Dnormal D1 D2 : ℝ) (hp : 1 < p)
    (haDatum : 0 < aDatum) (haStrip : 0 < aStrip) (hDn : 0 < Dnormal)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) :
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
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R0 : ℝ),0 < R0 → R0 ≤ 1/2 → Cscale*R0 ≤ μ →
      let P := joinTangentialNormal (z,0);
      ball P (2*R0) ⊆ K →
      aDatum*μ ≤ ‖smoothTangentDatumField f (Fin.last m) P‖ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (2*R0) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ μ) →
      ∀ (lo k : ℝ),0 ≤ lo → 0 ≤ k → lo ≤ k → aStrip*μ ≤ lo → k ≤ Dnormal*μ →
      ∀ (η χ χsource : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      tsupport η.toFun ⊆ ball P R0 → tsupport χ.toFun ⊆ ball P R0 →
      (∀ x,0 ≤ η.toFun x ∧ η.toFun x ≤ 1) →
      (∀ x,0 ≤ χ.toFun x ∧ χ.toFun x ≤ 1) →
      (∀ x,η.toFun x ≠ 0 → χ.toFun x=1) →
      (∀ y : EuclideanSpace ℝ (Fin m),
        PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        χsource.toFun x=1 → nativeFluxOwnLoad Q x=0) →
      (∀ x,η.toFun x ≠ 0 → χsource.toFun x=1) →
      ∀ g : ℝ,0 < g → g ≤ 1 → g ≤ μ →
      (∀ l x,|PDE.partialDeriv l η.toFun x| ≤ D1/g) →
      (∀ i j x,|PDE.partialDeriv j (PDE.partialDeriv i η.toFun) x| ≤ D2/g^2) →
      let N := partialDerivCLM (Fin.last m) (W+H);
      ∃ T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
          wkpBaseCoordinateCLM T x=k-min (max (wkpBaseCoordinateCLM N x) lo) k ∧
          ∀ j,wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
            if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
              -wkpCoordinateCLM (singleDerivIndex (m+1) j) N x else 0) ∧
        (∑ i,‖testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2) ≤
          C*μ^2/g^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
            (nativeCompactLowerSet N k η) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨Cp,hCp,hPhys⟩ := exists_actual_native_chart_physical_amplitude E
    (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt
  have hCpp : 0 < Cp := zero_lt_one.trans_le hCp
  obtain ⟨κ,D,Cscale,hκ,hκD,hD,hCs,hAnn⟩ :=
    exists_actual_source_large_datum_all_parameter_reference_annulus E
      (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt f hf aDatum Dnormal haDatum hDn.le
  have hκCp : 0 < κ/Cp := div_pos hκ hCpp
  have hκCpD : κ/Cp ≤ D := (div_le_self hκ.le hCp).trans hκD
  obtain ⟨C0,hC0,hEnergy⟩ :=
    exists_first_log_uniform_wide_reference_source_normal_strip_caccioppoli E hE hEi K V hK hKt hV hKV
      f hf J0 J1 hJ1 p (Cp*B0) (aStrip/Cp) (κ/Cp) D Dnormal D1 D2 hp
        (div_pos haStrip hCpp) hκCp hκCpD hD hDn hD1 hD2
  refine ⟨Cscale,C0*Cp^2,hCs,by positivity,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys z R0 hR hRhalf hscale
    P hBall hLarge hCap lo k hlo hk hlok hLow hkD η χ χsource hηR hχR hηrange hχrange hχ1 hη
    hZero hηχ g hg hg1 hgμ hDη hDDη N
  let Dom : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  let ν : ℝ := Cp*μ
  have hν : 0 < ν := mul_pos hCpp hμ
  have hμν : μ ≤ ν := by dsimp only [ν];nlinarith only [hCp,hμ]
  have hνB : ν ≤ Cp*B0 := mul_le_mul_of_nonneg_left hμB hCpp.le
  have hBallR : ball P R0 ⊆ K :=
    (ball_subset_ball (by linarith only [hR] : R0 ≤ 2*R0)).trans hBall
  have hηK := hηR.trans hBallR
  have hLowν : (aStrip/Cp)*ν ≤ lo := by
    have he : (aStrip/Cp)*ν=aStrip*μ := by dsimp only [ν];field_simp [hCpp.ne']
    rw [he];exact hLow
  have hkDν : k ≤ Dnormal*ν := hkD.trans (mul_le_mul_of_nonneg_left hμν hDn.le)
  have hA := hAnn W H hW hH μ hμ z R0 hR hRhalf hscale hBall hLarge hCap
  have hgeo : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      x ∈ K ∧ ∀ t ∈ Icc lo k,
        (κ/Cp)*ν ≤ ‖chartGradientMap E x
          (smoothTangentDatumField f (Fin.last m) x+t • EuclideanSpace.single (Fin.last m) 1)‖ ∧
        ‖chartGradientMap E x
          (smoothTangentDatumField f (Fin.last m) x+t • EuclideanSpace.single (Fin.last m) 1)‖ ≤ D*ν := by
    apply Filter.Eventually.of_forall
    intro x hx
    have hxR := hχR (subset_tsupport χ.toFun hx)
    refine ⟨hBallR hxR,?_⟩
    intro t ht
    have ht0 : 0 ≤ t := hlo.trans ht.1
    have htD : |t| ≤ Dnormal*μ := by rw [abs_of_nonneg ht0];exact ht.2.trans hkD
    have hax := hA x hxR t htD
    constructor
    · have he : (κ/Cp)*ν=κ*μ := by dsimp only [ν];field_simp [hCpp.ne']
      rw [he];exact hax.1
    · exact hax.2.trans (mul_le_mul_of_nonneg_left hμν (zero_le_one.trans hD))
  have hPhys0 := hPhys (W+H) (ball P (2*R0)) μ hBall hμ.le hCap
  have hupper : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ tsupport η.toFun →
      ‖chartGradientMap E x ((nativeH1GradientField Dom (W+H)).val (baseIndex (m+1) 1) x)‖ ≤ ν := by
    filter_upwards [hPhys0] with x hx hxs
    exact hx (ball_subset_ball (by linarith only [hR] : R0 ≤ 2*R0) (hηR hxs))
  have he := hEnergy b hb hbc hlog ν ε L hν hνB hε hL lo k hlo hk hlok hLowν hkDν θ hθ W H hH
    J CJ Q S A B GQ GS hsys η χ χsource hηK hηrange hχrange hχ1 hη hZero hηχ
      hgeo hupper g hg hg1 (hgμ.trans hμν) hDη hDDη
  let r := smoothTangentDatumField f (Fin.last m)
  let hr := smoothTangentDatumField_contDiff f hf (Fin.last m)
  let Y := nativeWindowCoordinates Dom θ
  let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε (one_pos.trans_le hL)
    b hb r hr (Fin.last m) K hK hKt (Dnormal*ν+1) Y N lo k hlo hk hlok θ
  have hbase := actual_source_native_strip_base_ae E hE hEi p ε L hε (one_pos.trans_le hL)
    b f hb hf K V hK hKt hV hKV θ hθ N lo k (Dnormal*ν) (Dnormal*ν+1)
      hlo hk hlok hkDν (by linarith)
  refine ⟨d.native.T,?_,?_⟩
  · filter_upwards [hbase,actual_native_capped_strip_reference_core E hE hEi p ε L hε
      (one_pos.trans_le hL) b hb r hr (Fin.last m) K hK hKt (Dnormal*ν+1) Y N lo k
        hlo hk hlok θ (Dnormal*ν) (by linarith) hkDν,
        nativeWindowCoordinates_actual_core_rows Dom θ V hV hθ] with x hb0 hc hy hxK
    have hθx : θ.toFun x=1 := hθ (hKV hxK)
    have hDθ : ∀ l,PDE.partialDeriv l θ.toFun x=0 := by
      intro l
      have hEq : θ.toFun =ᶠ[nhds x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (hV.mem_nhds (hKV hxK)) (fun y hy => hθ hy)
      change fderiv ℝ θ.toFun x (EuclideanSpace.single l 1)=0
      rw [hEq.fderiv_eq]
      simp
    obtain ⟨hY,hDY⟩ := hy (hKV hxK)
    have hYK : Y.val (baseIndex (m+1) 1) x ∈ K := by rw [hY];exact hxK
    have hcore := hc hYK hθx hDθ hDY
    exact ⟨hb0 hxK,hcore.2.2.2.1⟩
  · calc
      _ ≤ C0*ν^2/g^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (nativeCompactLowerSet N k η) := he
      _ = (C0*Cp^2)*μ^2/g^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (nativeCompactLowerSet N k η) := by dsimp only [ν];ring

end WeightedCalderon.CriticalRegularity
