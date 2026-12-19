module

public import CompactTestSources
public import PositiveSourceResidual
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Genuine compact-source integral functionals from a locally L1
column, on a physical domain containing an actual open regular region.
The true support, bounded test function and actual measure restrictions
prove integrability and linearity. Uniformly bounded shrinking tests
have zero integral by actual atomless Lebesgue dominated convergence.
These are generic integral lemmas; the raw singular kernel construction
supplies the local integrability premises, not a desired certificate.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}
variable (Ω R : TopologicalSpace.Opens (Space n))
    (hRΩ : (R : Set (Space n)) ⊆ (Ω : Set (Space n))) (g : Space n → ℝ)
    (hGloc : ∀ K : Set (Space n), IsCompact K → K ⊆ (R : Set (Space n)) →
      Integrable g (SobolevSpace.domainMeasure n K))

include hRΩ hGloc

 theorem column_integrable_mul_compact_test (φ : SmoothTest R) :
    Integrable (fun y => g y * φ y) (domainMeasure Ω) := by
  let K := tsupport (φ : Space n → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hKR : K ⊆ (R : Set (Space n)) := φ.tsupport_subset
  have hI := hGloc K hK hKR
  obtain ⟨B,hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hprod := hI.mul_bdd φ.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have hμ : (domainMeasure Ω).restrict K = SobolevSpace.domainMeasure n K := by
    rw [domainMeasure,Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr (hKR.trans hRΩ)]
  have hi : IntegrableOn (fun y => g y * φ y) K (domainMeasure Ω) := by
    change Integrable (fun y => g y * φ y) ((domainMeasure Ω).restrict K)
    rw [hμ]
    exact hprod
  apply hi.integrable_of_forall_notMem_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]

 def compactColumnIntegral : SmoothTest R →ₗ[ℝ] ℝ where
  toFun φ := ∫ y, g y * φ y ∂domainMeasure Ω
  map_add' φ ψ := by
    change (∫ y, g y * (φ y + ψ y) ∂domainMeasure Ω) = _
    simp only [mul_add,integral_add
      (column_integrable_mul_compact_test Ω R hRΩ g hGloc φ)
      (column_integrable_mul_compact_test Ω R hRΩ g hGloc ψ)]
  map_smul' t φ := by
    change (∫ y, g y * (t * φ y) ∂domainMeasure Ω) = _
    simp only [mul_left_comm (g _),integral_const_mul,smul_eq_mul,RingHom.id_apply]

 theorem compactColumnIntegral_nonnegative (hgn : ∀ y, 0 ≤ g y)
    (φ : SmoothTest R) (hφ : ∀ x ∈ R, 0 ≤ φ x) :
    0 ≤ compactColumnIntegral Ω R hRΩ g hGloc φ := by
  apply integral_nonneg
  intro y
  apply mul_nonneg (hgn y)
  by_cases hy : y ∈ R
  · exact hφ y hy
  · rw [image_eq_zero_of_notMem_tsupport (fun hs => hy (φ.tsupport_subset hs))]

 theorem compactColumnIntegral_tendsto_zero [NeZero n]
    (q : Space n) (K : Set (Space n)) (hK : IsCompact K) (hKR : K ⊆ (R : Set (Space n)))
    (f : ℕ → SmoothTest R) (hfs : ∀ k, tsupport (f k : Space n → ℝ) ⊆ K)
    (B : ℝ) (hbound : ∀ k y, |f k y| ≤ B)
    (hzero : ∀ y ≠ q, ∀ᶠ k : ℕ in atTop, f k y = 0) :
    Tendsto (fun k => compactColumnIntegral Ω R hRΩ g hGloc (f k)) atTop (𝓝 0) := by
  have hI := hGloc K hK hKR
  have hμ : (domainMeasure Ω).restrict K = SobolevSpace.domainMeasure n K := by
    rw [domainMeasure,Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr (hKR.trans hRΩ)]
  have heq (k : ℕ) : compactColumnIntegral Ω R hRΩ g hGloc (f k) =
      ∫ y, g y * f k y ∂SobolevSpace.domainMeasure n K := by
    change (∫ y, g y * f k y ∂domainMeasure Ω) = _
    calc
      _ = ∫ y in K, g y * f k y ∂domainMeasure Ω := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hy (hfs k hs)),mul_zero]
      _ = _ := by rw [hμ]
  have hAE : ∀ᵐ y ∂SobolevSpace.domainMeasure n K, y ≠ q := by simp [ae_iff]
  have hT : Tendsto (fun k => ∫ y, g y * f k y ∂SobolevSpace.domainMeasure n K) atTop (𝓝 0) := by
    rw [← integral_zero (μ := SobolevSpace.domainMeasure n K) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun y => B*|g y|)
    · exact fun k => hI.aestronglyMeasurable.mul (f k).continuous.aestronglyMeasurable
    · exact hI.abs.const_mul B
    · intro k
      filter_upwards with y
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbound k y) (abs_nonneg _)
    · filter_upwards [hAE] with y hy
      exact tendsto_const_nhds.congr' ((hzero y hy).mono fun k hk => by
        change (0 : ℝ) = g y * f k y
        rw [hk,mul_zero])
  exact hT.congr fun k => (heq k).symm

end WeightedCalderon.GreenSource
end
