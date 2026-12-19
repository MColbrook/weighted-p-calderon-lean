module

public import FirstLogNativeSourceStripCoercivity
public import ActualSourceStripBase
public import ActualSourceStripRows
public import FirstLogSourceWindowStripPrimitiveBounds
public import FirstLogNativeNormalizedNormalBulk
public import NativeNormalStripCaccioppoli
public import NormalStripScaleCancellation

/-! First-log family adapter (Codex AI) of the attributed
source-native normal-strip Caccioppoli with a cap-independent constant.
ONE C is selected before every original cap, amplitude, radius, actual
native weak source system and cutoffs. The true source constructs the
strip, every row, both reference primitives, the actual attained-strip
coercivity, Q/G bounds, genuine compact lower set, tail trace bounds and
Young absorptions. The actual sigma cancels. No energy, annulus, tensor,
trace or recurrence estimate is supplied as an assumption.
The displayed datum/cotangent/endpoint geometry and physical upper band
are still literal inputs for the subsequent finite-window realization.
No boundary De Giorgi or original closure regularity is inferred here.
Codex AI; attributed actual source, native trace and
real intrinsic-radius proofs in the imported source headers.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_normal_strip_caccioppoli {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a c Cg D0 D1 D2 : ℝ) (hp : 1 < p)
    (ha : 0 < a) (hc : 0 < c) (hCg : 0 < Cg) (hD0 : 0 < D0)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) :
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
      let hr := smoothTangentDatumField_contDiff f hf (Fin.last m)
      let Y := nativeWindowCoordinates D θ
      let N := partialDerivCLM (Fin.last m) (W+H)
      let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε
        (one_pos.trans_le hL) b hb r hr (Fin.last m) K hK hKt
          (D0*μ+1) Y N lo k hlo hk hlok θ
      let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η;
      (∑ i,‖q • wkpCoordinateCLM (singleDerivIndex (m+1) i) d.native.T‖^2) ≤
        C*μ^2/g^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (nativeCompactLowerSet N k η) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let r := smoothTangentDatumField f (Fin.last m)
  let hr := smoothTangentDatumField_contDiff f hf (Fin.last m)
  obtain ⟨CP,CR,hCP,hCR,hPrimitive⟩ := exists_first_log_uniform_source_window_strip_primitive_bounds
    E hE hEi K hK hKt V hV hKV J0 J1 hJ1 r hr (Fin.last m)
      p B0 a c Cg D0 hp ha hc hCg hD0
  obtain ⟨CB,hCB,hBulkSource⟩ := exists_first_log_uniform_native_normalized_bulk_bounds
    E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt J0 J1 hJ1 p B0 hp
  obtain ⟨α,hα,hCoerc⟩ := exists_first_log_uniform_source_native_positive_strip_coercivity
    E hE hEi K hK hKt f hf J0 J1 hJ1 p B0 a c Cg D0 hp ha hc hCg hD0
  let C0 := (2/α)*(
    ((((m+1 : ℕ) : ℝ)*(CB+2*CB*D1))^2+((m : ℝ)*(2*CR+2*CP*D1))^2)/α+
      (2*((m+1 : ℕ) : ℝ)*CB*(D1^2+D2)*D0+2*(m : ℝ)*D0*D1*(2*CR+CP*D1)))
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  refine ⟨1+C0,by positivity,?_⟩
  intro b hb hbc hlog μ ε L δ hμ hμB hε hL hδ hδ1 hδsmall A0 hA0 hnormal hOrth lo k hlo hk hlok hLow hkD
    θ hθ W H hH J CJ Q S A B GQ GS hsys η χ χsource hηK hηrange hχrange hχ1 hη
    hZero hηχ r0 hgeo D Pfield hupper g hg hg1 hgμ hDη hDDη hr0 Y N d q
  let σ : ℝ := (ε+μ^2)^((p-2)/2)
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  have hηK' : ∀ x,η.toFun x ≠ 0 → x ∈ K :=
    fun x hx => hηK (subset_tsupport η.toFun hx)
  have hgap1 : 0 ≤ D1/g := by positivity
  have hgap2 : 0 ≤ D2/g^2 := by positivity
  have hR0R : D0*μ < D0*μ+1 := by linarith
  have hbase := actual_source_native_strip_base_ae E hE hEi p ε L hε (one_pos.trans_le hL)
    b f hb hf K V hK hKt hV hKV θ hθ N lo k (D0*μ) (D0*μ+1)
    hlo hk hlok hkD hR0R
  have hrows := actual_source_native_strip_rows E hE hEi p ε L hε (one_pos.trans_le hL)
    b f hb hf K V hK hKt hV hKV θ hθ W H hH J CJ Q S A B GQ GS hsys.1
    lo k (D0*μ) (D0*μ+1) hlo hk hlok hkD hR0R η hηK'
  have hDT := hrows.mono (fun x hx h => (hx h).1)
  have hCurl := hrows.mono (fun x hx h => (hx h).2.1)
  have hchain := hrows.mono (fun x hx h => (hx h).2.2)
  have hT := hbase.mono (fun x hx h => hx (hηK h))
  have hp0 := hPrimitive b hb μ ε L δ hμ hμB hε hL hδ hδ1 hδsmall
    (D0*μ) (D0*μ+1) hR0R A0 hA0 hnormal hOrth N lo k hlo hk hlok
    hLow hkD hkD θ χ hθ hlog hgeo
  have hδpow : δ^(min 1 (p-1)) ≤ 1 :=
    Real.rpow_le_one hδ hδ1 (le_min zero_le_one (by linarith))
  have hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      ∀ i,i ≠ Fin.last m →
      |wkpBaseCoordinateCLM (d.native.P i) x| ≤ (CP*σ*μ)*wkpBaseCoordinateCLM d.native.T x := by
    filter_upwards [hp0,hbase,hgeo] with x hx hb0 hg0
    intro hχx i hi
    have ht0 : 0 ≤ wkpBaseCoordinateCLM d.native.T x := by
      rw [hb0 (hg0 hχx).1]
      exact sub_nonneg.mpr (min_le_right _ _)
    have hh := (hx hχx i hi).1
    have hcf : CP*δ^(min 1 (p-1))*σ*μ ≤ CP*σ*μ := by
      calc
        _ ≤ CP*1*σ*μ := by gcongr
        _ = _ := by ring
    simpa only using! hh.trans (mul_le_mul_of_nonneg_right hcf ht0)
  have hR : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      ∀ i,i ≠ Fin.last m →
      |wkpBaseCoordinateCLM (d.native.R i i) x| ≤ (CR*σ*(μ+1))*wkpBaseCoordinateCLM d.native.T x :=
    hp0.mono (fun x hx h i hi => (hx h i hi).2 i)
  have hgeoη := hgeo.mono (fun x hx (h : η.toFun x ≠ 0) => hx (by rw [hχ1 x h];norm_num))
  have hupperη := hupper.mono (fun x hx (h : η.toFun x ≠ 0) => hx (subset_tsupport η.toFun h))
  have hC := hCoerc b hb μ ε L δ hμ hμB hε hL hδ hδsmall A0 hnormal lo k hLow hlok hkD
    θ η W H hH J CJ Q S A B GQ GS hsys.1 hlog hgeoη hupperη
  have hB0 := hBulkSource b hb μ ε L hμ hμB hε hL θ W H J CJ Q S A B GQ GS hsys.1 hlog
    (tsupport η.toFun) hηK hupper
  have hQcap (i : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ nativeCompactLowerSet N k η →
        ‖wkpBaseCoordinateCLM (Q i) x‖ ≤ CB*σ*μ :=
    hB0.mono (fun x hx h => by rw [Real.norm_eq_abs];exact (hx h.1 i).1)
  have hGcap (i : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ nativeCompactLowerSet N k η →
        ‖GQ i (Fin.last m) x‖ ≤ CB*σ*μ :=
    hB0.mono (fun x hx h => by rw [Real.norm_eq_abs];exact (hx h.1 i).2)
  obtain ⟨_hJ,_hJc,_hLip,_hJ0,hNativeRows,_hglobal,_htrue,_hLaw⟩ := hsys.1
  have hEnergy := native_full_normal_strip_caccioppoli A Q S d.native.P B H
    (nativeFluxOwnLoad Q) GQ GS N d.native.T d.native.R lo k hlok η
    hDT hCurl (native_flux_own_load_weak_equation Q) hNativeRows.2.2.2.2 hsys.2.1 hsys.2.2 hchain hη
    α σ (CP*σ*μ) (CR*σ*(μ+1)) (CB*σ*μ) (CB*σ*μ) (D1/g) (D2/g^2)
    hα hσ (by positivity) (by positivity) (by positivity) (by positivity) hgap1 hgap2
    hC (hZero.mono (fun x hx h => hx (hηχ x h))) χ
    hηrange hχrange hDη hDDη hχ1 hP hR hT hQcap hGcap
  have hCancel := normal_source_strip_energy_radius_bound
    ((m+1 : ℕ) : ℝ) (m : ℝ) α CB CB CP CR D0 D1 D2 μ σ g (k-lo)
    ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real (nativeCompactLowerSet N k η))
    (∑ i,‖q • wkpCoordinateCLM (singleDerivIndex (m+1) i) d.native.T‖^2)
    (by positivity) (by positivity) hα hCB.le hCB.le hCP.le hCR.le hD0.le hD1 hD2
    hμ hσ hg hg1 hgμ (by linarith) measureReal_nonneg hEnergy
  have hc0 := mul_le_mul_of_nonneg_right (by linarith : C0 ≤ 1+C0) (sq_nonneg μ)
  have hd0 := div_le_div_of_nonneg_right hc0 (sq_nonneg g)
  exact hCancel.trans (mul_le_mul_of_nonneg_right hd0 measureReal_nonneg)

end WeightedCalderon.CriticalRegularity
