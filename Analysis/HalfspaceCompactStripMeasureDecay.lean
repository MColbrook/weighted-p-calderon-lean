module

public import HalfspaceCompactStripSobolev
public import HalfspaceCompactStripHeight
public import BallNormFactors

/-! Genuine lower-set measure gain from the actual compact strip estimate.
The no-trace reflected-H1 Sobolev theorem, actual derivative-cutoff moment
and literal clamp height are used on the SAME T. The displayed scalar
Caccioppoli premise is a functional interface discharged by
ActualSourceStripCaccioppoli, not an assumed final PDE theorem.
The exact q/2 power and (2R)^dimension normalization are retained.
Only the cutoff lower set has finite measure, derived from its support.
Codex AI; attributed actual native Sobolev/height calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling WeightedCalderon.Extension
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_compact_lower_strip_measure_decay {m : ℕ}
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    ∃ Cs : ℝ,0 < Cs ∧
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))),P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R →
      ∀ (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (lo h k : ℝ),lo ≤ h → h < k →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      tsupport η.toFun ⊆ ball P R →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ tsupport η.toFun →
        wkpBaseCoordinateCLM T x=k-min (max (wkpBaseCoordinateCLM N x) lo) k) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 → ∀ i,
        wkpCoordinateCLM (singleDerivIndex (m+1) i) T x=
          if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
            -wkpCoordinateCLM (singleDerivIndex (m+1) i) N x else 0) →
      ∀ C D D1 μ g : ℝ,0 ≤ C → 0 ≤ D → 0 ≤ D1 → 0 < μ → 0 < g →
      k-lo ≤ D*μ → (∀ i x,|PDE.partialDeriv i η.toFun x| ≤ D1/g) →
      (∑ i,‖testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
        wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2) ≤
          C*μ^2/g^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
            (nativeCompactLowerSet N k η) →
      ∀ O : Set (EuclideanSpace ℝ (Fin (m+1))),MeasurableSet O →
      (∀ x ∈ O,η.toFun x=1) →
      let a := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (O ∩ {x | wkpBaseCoordinateCLM N x < h})
      let e := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (nativeCompactLowerSet N k η);
      a ≤ (Cs^2*(2*R)^2*(2*C+2*((m+1 : ℕ) : ℝ)*D1^2*D^2)*μ^2/g^2/(k-h)^2)^(q.toReal/2)*
        e^(q.toReal/2) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨Cs,hCs,hSob⟩ := exists_halfspace_compact_lower_strip_sobolev (m := m) hq2 hq
  refine ⟨Cs,hCs,?_⟩
  intro P hP R hR N T lo h k hloh hhk η hηball hT hDT
    C D D1 μ g hC hD hD1 hμ hg hheight hDη hEnergy O hO hone a e
  have hlok : lo ≤ k := hloh.trans hhk.le
  obtain ⟨hm,hs⟩ := hSob P hP R hR N T lo k hlok η hηball hT hDT
    (D1/g) (by positivity) hDη
  have hOη : O ⊆ tsupport η.toFun := fun x hx =>
    subset_tsupport η.toFun (by change η.toFun x ≠ 0;rw [hone x hx];norm_num)
  have hμO : domainMeasure (m+1) (HalfSpace.upper (m+1)) O ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ domainMeasure (m+1) (HalfSpace.upper (m+1)) (tsupport η.toFun) :=
        measure_mono hOη
      _ ≤ volume (tsupport η.toFun) := Measure.restrict_apply_le _ _
      _ < ∞ := η.hasCompactSupport.measure_lt_top
  have hHeight := halfspace_compact_lower_strip_measure_height_bound hq2 hqtop N T
    lo h k hloh hhk O hO hμO η hone (hT.mono (fun x hx hy => hx (hOη hy))) hm
  let v := (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (nativeCompactLowerSet N k η)
  let X := ∑ i,‖testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
    wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2
  let Cgrad := 2*C+2*((m+1 : ℕ) : ℝ)*D1^2*D^2
  have hHsq := pow_le_pow_left₀ (sub_nonneg.mpr hlok) hheight 2
  have hM0 := mul_le_mul_of_nonneg_left hHsq (sq_nonneg (D1/g))
  have hM : (D1/g)^2*(k-lo)^2 ≤ D1^2*D^2*μ^2/g^2 := by
    calc
      _ ≤ (D1/g)^2*(D*μ)^2 := hM0
      _ = _ := by ring
  have hMv := mul_le_mul_of_nonneg_right hM (show 0 ≤ v from measureReal_nonneg)
  have hM2 := mul_le_mul_of_nonneg_left hMv (by positivity : 0 ≤ 2*((m+1 : ℕ) : ℝ))
  have hX2 : 2*X ≤ 2*(C*μ^2/g^2*v) :=
    mul_le_mul_of_nonneg_left hEnergy (by norm_num : (0 : ℝ) ≤ 2)
  have hBracket : 2*X+2*((m+1 : ℕ) : ℝ)*(D1/g)^2*(k-lo)^2*v ≤
      Cgrad*μ^2/g^2*v := by
    calc
      _ = 2*X+2*((m+1 : ℕ) : ℝ)*((D1/g)^2*(k-lo)^2*v) := by ring
      _ ≤ 2*(C*μ^2/g^2*v)+
          2*((m+1 : ℕ) : ℝ)*(D1^2*D^2*μ^2/g^2*v) := add_le_add hX2 hM2
      _ = _ := by dsimp only [Cgrad];ring
  have hScaled := mul_le_mul_of_nonneg_left hBracket
    (by positivity : 0 ≤ Cs^2*(normFactor (m+1) (2*R) 2)^2*(2*R)^2)
  have hMainNorm := hs.trans hScaled
  have hMul := (mul_le_mul_of_nonneg_left hHeight
    (sq_nonneg (normFactor (m+1) (2*R) q))).trans hMainNorm
  have hFactor := ball_normFactor_sq_mul_measure (m+1) (by positivity : 0 < 2*R) q
    ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real (O ∩ {x | wkpBaseCoordinateCLM N x < h}))
    measureReal_nonneg
  let B := Cs^2*(2*R)^2*Cgrad*μ^2/g^2
  have hBound : (k-h)^2*a^(2/q.toReal) ≤ B*e := by
    calc
      _ = (normFactor (m+1) (2*R) q)^2*
          ((k-h)^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
            (O ∩ {x | wkpBaseCoordinateCLM N x < h})^(2/q.toReal)) := by
        dsimp only [a]
        rw [← hFactor]
        ring
      _ ≤ _ := hMul
      _ = B*e := by
        rw [ball_normFactor_sq_two (m+1) (by positivity : 0 < 2*R)]
        dsimp only [B,e,v]
        ring
  have ha : 0 ≤ a := by dsimp only [a];positivity
  have he : 0 ≤ e := by dsimp only [e];positivity
  have hB : 0 ≤ B := by dsimp only [B,Cgrad];positivity
  have hq0 : q ≠ 0 := ne_of_gt ((by norm_num : (0 : ENNReal) < 2).trans_le hq2)
  have hr := superlinear_measure_bound_of_height_rpow ha he hB (sub_pos.mpr hhk)
    (ENNReal.toReal_pos hq0 hqtop) hBound
  simpa only [B,Cgrad] using hr

end WeightedCalderon.CriticalRegularity
