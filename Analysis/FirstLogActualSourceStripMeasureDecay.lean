module

public import FirstLogActualSourceStripCaccioppoli
public import HalfspaceCompactStripMeasureDecay

/-! First-log uniform adaptation (Codex AI) of the attributed
actual source-native lower-set gain, with the scalar energy premise discharged.
The preceding source constructor selects C before every original cap, radius
and native state. The SAME actual source strip, true no-trace reflected-H1
Sobolev theorem, real cutoff moment and literal plateau height derive the
displayed normalized q/2 measure gain. No energy, Sobolev, height, annulus,
tensor, trace or recurrence estimate is supplied as a hypothesis.
Literal actual source row/geometry/core inputs remain as displayed.
Boundary infinite iteration, finite-window realization and original closure
are later obligations. Codex AI; attribution in imports.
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

theorem exists_first_log_uniform_source_normal_strip_measure_decay {m : ℕ}
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a c Cg D0 D1 D2 : ℝ) (hp : 1 < p)
    (ha : 0 < a) (hc : 0 < c) (hCg : 0 < Cg) (hD0 : 0 < D0)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) :
    ∃ C Cs : ℝ,0 < C ∧ 0 < Cs ∧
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
      ∀ (η χ χsource : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      tsupport η.toFun ⊆ K →
      (∀ x,0 ≤ η.toFun x ∧ η.toFun x ≤ 1) →
      (∀ x,0 ≤ χ.toFun x ∧ χ.toFun x ≤ 1) →
      (∀ x,η.toFun x ≠ 0 → χ.toFun x=1) →
      (∀ y : EuclideanSpace ℝ (Fin m),
        PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        χsource.toFun x=1 → nativeFluxOwnLoad Q x=0) →
      (∀ x,η.toFun x ≠ 0 → χsource.toFun x=1) →
      let r := smoothTangentDatumField f (Fin.last m);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
        x ∈ K ∧ ‖chartGradientMap E x‖ ≤ Cg ∧
        ‖r x‖ ≤ δ*μ/(2*Cg) ∧ ‖chartGradientMap E x-A0‖ ≤ δ/(2*D0) ∧
        ‖chartGradientMap E x (r x+lo • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ ∧
        ‖chartGradientMap E x (r x+k • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Pfield := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ tsupport η.toFun →
        ‖chartGradientMap E x (Pfield.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      ∀ g : ℝ,0 < g → g ≤ 1 → g ≤ μ →
      (∀ l x,|PDE.partialDeriv l η.toFun x| ≤ D1/g) →
      (∀ i j x,|PDE.partialDeriv j (PDE.partialDeriv i η.toFun) x| ≤ D2/g^2) →
      ∀ (Pcenter : EuclideanSpace ℝ (Fin (m+1))),Pcenter ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R → tsupport η.toFun ⊆ ball Pcenter R →
      let hr := smoothTangentDatumField_contDiff f hf (Fin.last m)
      let Y := nativeWindowCoordinates D θ
      let N := partialDerivCLM (Fin.last m) (W+H)
      let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε
        (one_pos.trans_le hL) b hb r hr (Fin.last m) K hK hKt
          (D0*μ+1) Y N lo k hlo hk hlok θ;
      ∀ h : ℝ,lo ≤ h → h < k →
      ∀ O : Set (EuclideanSpace ℝ (Fin (m+1))),MeasurableSet O →
      (∀ x ∈ O,η.toFun x=1) →
      let a0 := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (O ∩ {x | wkpBaseCoordinateCLM N x < h})
      let e0 := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (nativeCompactLowerSet N k η);
      a0 ≤ (Cs^2*(2*R)^2*(2*C+2*((m+1 : ℕ) : ℝ)*D1^2*D0^2)*
        μ^2/g^2/(k-h)^2)^(q.toReal/2)*e0^(q.toReal/2) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨C,hC,hCacci⟩ := exists_first_log_uniform_source_normal_strip_caccioppoli
    E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 a c Cg D0 D1 D2
    hp ha hc hCg hD0 hD1 hD2
  obtain ⟨Cs,hCs,hMeasure⟩ := exists_halfspace_compact_lower_strip_measure_decay
    (m := m) hq2 hqtop hq
  refine ⟨C,Cs,hC,hCs,?_⟩
  intro b hb hbc hlog μ ε L δ hμ hμB hε hL hδ hδ1 hδsmall A0 hA0 hnormal hOrth lo k hlo hk hlok hLow hkD
    θ hθ W H hH J CJ Q S A B GQ GS hsys η χ χsource hηK hηrange hχrange hχ1 hη
    hZero hηχ r hgeo D Pfield hupper g hg hg1 hgμ hDη hDDη Pcenter hP R hR hηball
    hr Y N d h hloh hhk O hO hone a0 e0
  have hEnergy := hCacci b hb hbc hlog μ ε L δ hμ hμB hε hL hδ hδ1 hδsmall A0 hA0 hnormal hOrth
    lo k hlo hk hlok hLow hkD θ hθ W H hH J CJ Q S A B GQ GS hsys
    η χ χsource hηK hηrange hχrange hχ1 hη hZero hηχ hgeo hupper
    g hg hg1 hgμ hDη hDDη
  have hR0R : D0*μ < D0*μ+1 := by linarith
  have hrows := actual_source_native_strip_rows E hE hEi p ε L hε (one_pos.trans_le hL)
    b f hb hf K V hK hKt hV hKV θ hθ W H hH J CJ Q S A B GQ GS hsys.1
    lo k (D0*μ) (D0*μ+1) hlo hk hlok hkD hR0R η
    (fun x hx => hηK (subset_tsupport η.toFun hx))
  have hDT := hrows.mono (fun x hx he => (hx he).1)
  have hbase := actual_source_native_strip_base_ae E hE hEi p ε L hε (one_pos.trans_le hL)
    b f hb hf K V hK hKt hV hKV θ hθ N lo k (D0*μ) (D0*μ+1)
    hlo hk hlok hkD hR0R
  have hT := hbase.mono (fun x hx he => hx (hηK he))
  exact hMeasure Pcenter hP R hR N d.native.T lo h k hloh hhk η hηball hT hDT
    C D0 D1 μ g hC.le hD0.le hD1 hμ hg (by linarith) hDη hEnergy O hO hone

end WeightedCalderon.CriticalRegularity
