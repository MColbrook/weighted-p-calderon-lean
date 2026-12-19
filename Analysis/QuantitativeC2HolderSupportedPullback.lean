module
public import QuantitativeActualC2HolderFixedProduct
public import SourceExtension
import Mathlib.Tactic
/-! Genuine bounded fixed smooth pullback and supported pullback operators
on the FULL actual C2,alpha space. Fixed chart maps need not have globally
bounded derivatives: an actual compact cutoff constructs a smooth compact
map agreeing where the fixed scalar multiplier is active. Every constant is
chosen BEFORE the unknown C2,alpha map, which needs no C3 regularity.
Codex AI; attributed compact cutoff construction,
actual Leibniz and quantitative C2 chain proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_C2_holder_smooth_compact_pullback_bound
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : X → E) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (a : ℝ≥0) (ha : a ≤ 1) :
    ∃ K : ℝ,0 < K ∧ ∀ f : ActualBoundedC2Holder (E := E) (F := F) a,
      ∃ v : ActualBoundedC2Holder (E := X) (F := F) a,
        v.1=f.1 ∘ g ∧ actualC2HolderNorm v ≤ K*actualC2HolderNorm f := by
  letI : NormedAddCommGroup (X →L[ℝ] E) := inferInstance
  letI : NormedSpace ℝ (X →L[ℝ] E) := inferInstance
  obtain ⟨M,_hM,hCap,hTop⟩ := exists_actual_smooth_compact_finite_holder_budget
    (fderiv ℝ g) (hg.fderiv_right (by simp)) (hgc.fderiv ℝ) 1 a ha
  exact exists_actual_C2_holder_pullback_norm_bound (F := F)
    g (hg.of_le (by simp)) M M a ha hCap hTop

theorem exists_actual_C2_holder_supported_pullback_bound
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (g : EuclideanSpace ℝ (Fin n) → E) (hg : ContDiff ℝ ∞ g)
    (a : ℝ≥0) (ha : a ≤ 1) :
    ∃ K : ℝ,0 < K ∧ ∀ f : ActualBoundedC2Holder (E := E) (F := ℝ) a,
      ∃ v : ActualBoundedC2Holder (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) a,
        v.1=(fun x => χ x*f.1 (g x)) ∧ HasCompactSupport v.1 ∧
          actualC2HolderNorm v ≤ K*actualC2HolderNorm f := by
  obtain ⟨ψ,V,hψ,hψc,_hψU,_hV,hKV,_hVU,hψOne,_hψRange⟩ :=
    Extension.exists_cutoff_one_near_compact (tsupport χ) univ hχc isOpen_univ (subset_univ _)
  let ghat : EuclideanSpace ℝ (Fin n) → E := fun x => ψ x • g x
  have hghat : ContDiff ℝ ∞ ghat := hψ.smul hg
  have hghatC : HasCompactSupport ghat := hψc.smul_right
  obtain ⟨KP,hKP,hPull⟩ := exists_actual_C2_holder_smooth_compact_pullback_bound
    (F := ℝ) ghat hghat hghatC a ha
  obtain ⟨MC,_hMC,hχCap,hχTop⟩ := exists_actual_smooth_compact_finite_holder_budget χ hχ hχc 2 a ha
  obtain ⟨KM,hKM,hMul⟩ := exists_actual_C2_holder_fixed_bilinear_norm_bound
    (ContinuousLinearMap.mul ℝ ℝ) χ (hχ.of_le (by simp)) MC MC a ha hχCap hχTop
  refine ⟨KM*KP,mul_pos hKM hKP,?_⟩
  intro f
  obtain ⟨u,huEq,huNorm⟩ := hPull f
  obtain ⟨v,hvEq,hvNorm⟩ := hMul u
  have hFormula : v.1=(fun x => χ x*f.1 (g x)) := by
    rw [hvEq,huEq]
    funext x
    change f.1 (ghat x)*χ x=χ x*f.1 (g x)
    by_cases hx : χ x=0
    · rw [hx,mul_zero,zero_mul]
    · have hψx := hψOne (hKV (subset_tsupport χ hx))
      have hGX : ghat x=g x := by
        dsimp only [ghat]
        rw [hψx,one_smul]
      rw [hGX,mul_comm]
  refine ⟨v,hFormula,?_,?_⟩
  · rw [hFormula]
    exact hχc.mul_right
  · exact hvNorm.trans ((mul_le_mul_of_nonneg_left huNorm hKM.le).trans_eq (by ring))

end WeightedCalderon.CriticalRegularity
