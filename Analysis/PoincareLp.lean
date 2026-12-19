module

public import WeakProblemBridge
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# A genuine zero-trace Poincare consequence for every real p>1

We reuse Mathlib's kernel-proved Gagliardo--Nirenberg--Sobolev inequality at
gradient exponent one, and its finite-measure comparison of Lp seminorms.
In dimension n>=2 these give an L1 Poincare inequality for the actual smooth
compactly supported functions. The actual W_0^{1,p} approximation then shows
that a zero weak gradient forces a zero function a.e., for every real p>1.

This avoids assuming a Poincare inequality as a field or restricting the
paper's exponent to p=2. Constants are explicit symbolic finite quantities;
no numerical approximation or native execution is used.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

/-- Restricting to a measurable set containing the actual support does not
change the actual Lp seminorm. -/
theorem eLpNorm_restrict_eq_of_tsupport_subset {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] (Ω : TopologicalSpace.Opens (Space n))
    (f : Space n → F) (p : ℝ≥0∞) (hf : tsupport f ⊆ (Ω : Set (Space n))) :
    eLpNorm f p (domainMeasure Ω) = eLpNorm f p volume := by
  classical
  have hindicator : (Ω : Set (Space n)).indicator f = f := by
    funext x
    by_cases hx : x ∈ (Ω : Set (Space n))
    · simp [hx]
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hf h))
      simp [hx, hfx]
  rw [domainMeasure, ← eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
    hindicator]

/-- Riesz duality identifies the actual gradient norm and derivative norm.
The C1 hypothesis supplies genuine strong measurability of both functions. -/
theorem eLpNorm_fderiv_eq_gradient {n : ℕ} (f : Space n → ℝ)
    (hf : ContDiff ℝ 1 f) (p : ℝ≥0∞) (μ : Measure (Space n)) :
    eLpNorm (fderiv ℝ f) p μ = eLpNorm (gradient f) p μ := by
  have hF := hf.continuous_fderiv one_ne_zero
  have hG : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp hF
  apply eLpNorm_congr_norm_ae hF.aestronglyMeasurable hG.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    exact ((InnerProductSpace.toDual ℝ (Space n)).symm.norm_map (fderiv ℝ f x)).symm)

/-- The symbolic finite constant in the L1 test-function Poincare bound. -/
def onePoincareConstant {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) : ℝ≥0∞ :=
  (MeasureTheory.eLpNormLESNormFDerivOneConst (volume : Measure (Space n))
    (NNReal.conjExponent (n : ℝ≥0)) : ℝ≥0∞) *
      (domainMeasure Ω univ) ^ (1 - 1 / (NNReal.conjExponent (n : ℝ≥0) : ℝ))

/-- The constant is genuinely finite on a finite-volume domain, for n>=2. -/
theorem onePoincareConstant_ne_top {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (hn : 2 ≤ n)
    [IsFiniteMeasure (domainMeasure Ω)] : onePoincareConstant Ω ≠ (⊤ : ℝ≥0∞) := by
  have hnn : 1 < (n : ℝ≥0) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
  have hq : NNReal.HolderConjugate (n : ℝ≥0) (NNReal.conjExponent (n : ℝ≥0)) :=
    .conjExponent hnn
  have hqp : 0 < (NNReal.conjExponent (n : ℝ≥0) : ℝ) := hq.coe.symm.pos
  have hq1 : 1 ≤ (NNReal.conjExponent (n : ℝ≥0) : ℝ) := hq.coe.symm.lt.le
  have hexp : 0 ≤ 1 - 1 / (NNReal.conjExponent (n : ℝ≥0) : ℝ) := by
    exact sub_nonneg.mpr ((div_le_one hqp).mpr hq1)
  unfold onePoincareConstant
  finiteness

/-- L1 Poincare for the actual C_c^infinity test functions. Its proof is the
actual Gagliardo--Nirenberg--Sobolev theorem followed by finite-volume Holder. -/
theorem testFunction_poincare_one {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (hn : 2 ≤ n) (φ : SmoothTest Ω) :
    eLpNorm (φ : Space n → ℝ) 1 (domainMeasure Ω) ≤
      onePoincareConstant Ω * eLpNorm (gradient (φ : Space n → ℝ)) 1 (domainMeasure Ω) := by
  let q : ℝ≥0 := NNReal.conjExponent (n : ℝ≥0)
  have hnn : 1 < (n : ℝ≥0) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
  have hq : NNReal.HolderConjugate (n : ℝ≥0) q := .conjExponent hnn
  have hrank : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hqRank : NNReal.HolderConjugate (Module.finrank ℝ (Space n)) q := by
    simpa only [hrank] using hq
  have hC1 : ContDiff ℝ 1 (φ : Space n → ℝ) := φ.contDiff.of_le (by simp)
  have hgns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one
    (volume : Measure (Space n)) hC1 φ.hasCompactSupport hqRank
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq.symm.lt.le
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := domainMeasure Ω) hq1 φ.continuous.aestronglyMeasurable
  have hfd : tsupport (fderiv ℝ (φ : Space n → ℝ)) ⊆ (Ω : Set (Space n)) :=
    (tsupport_fderiv_subset ℝ).trans φ.tsupport_subset
  have hrestrict := eLpNorm_restrict_eq_of_tsupport_subset Ω
    (fderiv ℝ (φ : Space n → ℝ)) 1 hfd
  calc
    eLpNorm (φ : Space n → ℝ) 1 (domainMeasure Ω) ≤
        eLpNorm (φ : Space n → ℝ) q (domainMeasure Ω) *
          (domainMeasure Ω univ) ^ (1 - 1 / (q : ℝ)) := by simpa using hcmp
    _ ≤ eLpNorm (φ : Space n → ℝ) q volume *
          (domainMeasure Ω univ) ^ (1 - 1 / (q : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (eLpNorm_restrict_le (φ : Space n → ℝ) q volume (Ω : Set (Space n))) zero_le
    _ ≤ ((MeasureTheory.eLpNormLESNormFDerivOneConst (volume : Measure (Space n)) q : ℝ≥0∞) *
          eLpNorm (fderiv ℝ (φ : Space n → ℝ)) 1 volume) *
          (domainMeasure Ω univ) ^ (1 - 1 / (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hgns zero_le
    _ = onePoincareConstant Ω *
          eLpNorm (gradient (φ : Space n → ℝ)) 1 (domainMeasure Ω) := by
      rw [← hrestrict, eLpNorm_fderiv_eq_gradient (φ : Space n → ℝ) hC1]
      unfold onePoincareConstant
      dsimp only [q]
      ring

/-- Finite-volume comparison passes actual Lp seminorm convergence to L1
for every real p>1; no integrability assumption is hidden in the notation. -/
theorem tendsto_eLpNorm_one_of_tendsto_eLpNorm {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] (Ω : TopologicalSpace.Opens (Space n))
    (p : ℝ) (hp : 1 < p) [IsFiniteMeasure (domainMeasure Ω)]
    (f : ℕ → Space n → F)
    (hf : Tendsto (fun k => eLpNorm (f k) (ENNReal.ofReal p) (domainMeasure Ω))
      atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k) 1 (domainMeasure Ω)) atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  let C : ℝ≥0∞ := (domainMeasure Ω univ) ^ (1 - 1 / p)
  have hexp : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  have hC : C ≠ (⊤ : ℝ≥0∞) := by dsimp only [C]; finiteness
  have hbound (k : ℕ) : eLpNorm (f k) 1 (domainMeasure Ω) ≤
      eLpNorm (f k) (ENNReal.ofReal p) (domainMeasure Ω) * C := by
    simpa [C, ENNReal.toReal_ofReal hp0.le] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := f k)
        (μ := domainMeasure Ω) hpenn (by norm_num : (0 : ℝ≥0∞) < 1))
  have hmul := ENNReal.Tendsto.mul_const hf (Or.inr hC)
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
  exact hzero.squeeze (by simpa only [zero_mul] using hmul) (fun _ => zero_le) hbound

/-- Boundedness supplies actual finite Lebesgue measure. -/
theorem SmoothBoundedDomain.domainMeasure_finite {n : ℕ} (D : SmoothBoundedDomain n) :
    IsFiniteMeasure (domainMeasure D.carrier) := by
  constructor
  have hcl := D.bounded.isCompact_closure.measure_lt_top (μ := (volume : Measure (Space n)))
  have hΩ : volume (D.carrier : Set (Space n)) < (⊤ : ℝ≥0∞) :=
    lt_of_le_of_lt (measure_mono subset_closure) hcl
  simpa [domainMeasure] using hΩ

/-- Genuine zero-trace uniqueness for the scalar function: simultaneous
C_c^infinity approximation and a zero gradient imply a zero value a.e.
The exponent is every real p>1, not only the Hilbert case. -/
theorem hasZeroTrace_eq_zero_of_gradient_zero {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    {u : Space n → ℝ} {g : Space n → Space n}
    (hz : HasZeroTrace D.carrier p u g) (hg : g =ᵐ[domainMeasure D.carrier] 0) :
    u =ᵐ[domainMeasure D.carrier] 0 := by
  let : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  obtain ⟨φ, hφu, hφg⟩ := hz
  have hgrad_eq (k : ℕ) :
      eLpNorm (gradient (φ k : Space n → ℝ)) (ENNReal.ofReal p) (domainMeasure D.carrier) =
        eLpNorm (fun x => gradient (φ k : Space n → ℝ) x - g x)
          (ENNReal.ofReal p) (domainMeasure D.carrier) := by
    apply eLpNorm_congr_ae
    filter_upwards [hg] with x hx
    simp [hx]
  have hgradp : Tendsto (fun k => eLpNorm (gradient (φ k : Space n → ℝ))
      (ENNReal.ofReal p) (domainMeasure D.carrier)) atTop (𝓝 0) := by
    convert hφg using 1
    funext k
    exact hgrad_eq k
  have hgrad1 := tendsto_eLpNorm_one_of_tendsto_eLpNorm D.carrier p hp
    (fun k => gradient (φ k : Space n → ℝ)) hgradp
  have hvalue1 := tendsto_eLpNorm_one_of_tendsto_eLpNorm D.carrier p hp
    (fun k x => φ k x - u x) hφu
  have hC := onePoincareConstant_ne_top D.carrier hn
  have hsmall : Tendsto (fun k => eLpNorm (φ k : Space n → ℝ) 1
      (domainMeasure D.carrier)) atTop (𝓝 0) := by
    have hmul := ENNReal.Tendsto.const_mul hgrad1 (Or.inr hC)
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
    exact hzero.squeeze (by simpa only [mul_zero] using hmul) (fun _ => zero_le)
      (fun k => testFunction_poincare_one D.carrier hn (φ k))
  have hbound (k : ℕ) : eLpNorm u 1 (domainMeasure D.carrier) ≤
      eLpNorm (fun x => φ k x - u x) 1 (domainMeasure D.carrier) +
        eLpNorm (φ k : Space n → ℝ) 1 (domainMeasure D.carrier) := by
    have hu : u = (fun x => u x - φ k x) + (φ k : Space n → ℝ) := by
      funext x
      simp
    have hneg : (fun x => u x - φ k x) = -(fun x => φ k x - u x) := by
      funext x
      simp
    calc
      eLpNorm u 1 (domainMeasure D.carrier) =
          eLpNorm ((fun x => u x - φ k x) + (φ k : Space n → ℝ)) 1
            (domainMeasure D.carrier) := congrArg (fun f => eLpNorm f 1 _) hu
      _ ≤ eLpNorm (fun x => u x - φ k x) 1 (domainMeasure D.carrier) +
            eLpNorm (φ k : Space n → ℝ) 1 (domainMeasure D.carrier) := eLpNorm_add_le le_rfl
      _ = _ := by rw [hneg, eLpNorm_neg]
  have hlim := hvalue1.add hsmall
  have hle : eLpNorm u 1 (domainMeasure D.carrier) ≤ 0 :=
    ge_of_tendsto (by simpa only [add_zero] using hlim) (Filter.Eventually.of_forall hbound)
  exact (eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)).mp (le_antisymm hle zero_le)

end WeightedCalderon.WeakProblem

end
