module

public import JointCutoffRemainder
public import PDE.Analysis.Calculus.IntegrationByParts.CompactSupport

/-! True compact annular vector fluxes, despite arbitrary background and
slice values elsewhere. The gradient of an actual plateau cutoff vanishes
off its transition carrier. Actual smoothness there gives a global smooth
compact flux; its literal divergence has zero Lebesgue integral.
Reuse: PDEAtlas directional integration by parts and Mathlib locality.
New proof: Codex AI. No Green or parametrix identity
is a premise. The finite-dimensional calculus includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Topology

variable {n : ℕ}

 theorem cutoff_gradient_zero_off_transition (χ : Space n → ℝ)
    (B : Set (Space n)) (hB : IsOpen B) (hχone : ∀ x ∈ B, χ x = 1)
    (x : Space n) (hx : x ∉ tsupport χ \ B) : gradient χ x = 0 := by
  by_cases hs : x ∈ tsupport χ
  · have hb : x ∈ B := by
      by_contra hb
      exact hx ⟨hs,hb⟩
    have heq : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hB.mem_nhds hb] with z hz
      exact hχone z hz
    rw [heq.gradient_eq,gradient_fun_const]
  · simp only [gradient,fderiv_of_notMem_tsupport ℝ hs,map_zero]

 theorem annularFlux_smooth_compact
    (U : Set (Space n)) (hU : IsOpen U) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0) (χ : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ U) (hχc : HasCompactSupport χ)
    (B : Set (Space n)) (hB : IsOpen B) (hχone : ∀ x ∈ B, χ x = 1)
    (htrans : tsupport χ \ B ⊆ U)
    (u v : Space n → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (u x * v x) • fluxDerivative p (γ x) (a x) (gradient χ x)) ∧
    HasCompactSupport (fun x => (u x * v x) • fluxDerivative p (γ x) (a x) (gradient χ x)) := by
  apply BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact U (tsupport χ \ B)
    hU (hχc.diff hB) htrans
  · exact (hu.mul hv).smul
      ((NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical U hU p γ a hγ ha hne).clm_apply
        (NonlinearRegularity.gradient_contDiffOn_infty U hU χ hχ))
  · intro x hx
    rw [cutoff_gradient_zero_off_transition χ B hB hχone x hx,map_zero,smul_zero]

 theorem compactFlux_integral_divergence_eq_zero
    (V : Space n → Space n) (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hVc : HasCompactSupport V) :
    Integrable (Profile.euclideanDivergence V) ∧ (∫ x, Profile.euclideanDivergence V x) = 0 := by
  have hc (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun x => V x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hV
  have hcomp (i : Fin n) : HasCompactSupport (fun x => V x i) :=
    hVc.comp_left (g := fun z : Space n => z i) (by rfl)
  have hc1 (i : Fin n) : ContDiff ℝ 1 (fun x => V x i) := (hc i).of_le (by simp)
  have hint (i : Fin n) : Integrable (PDE.partialDeriv i (fun x => V x i)) :=
    ((hc1 i).continuous_fderiv (by norm_num)).clm_apply
      continuous_const |>.integrable_of_hasCompactSupport ((hcomp i).fderiv_apply ℝ (EuclideanSpace.single i 1))
  have hzero (i : Fin n) : (∫ x, PDE.partialDeriv i (fun x => V x i) x) = 0 :=
    PDE.integral_fderiv_eq_zero_of_hasCompactSupport ((hc i).of_le (by simp)) (hcomp i) (EuclideanSpace.single i 1)
  have heq : Profile.euclideanDivergence V = fun x => ∑ i : Fin n, PDE.partialDeriv i (fun y => V y i) x :=
    funext (euclideanDivergence_eq_partial_sum V)
  rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ => hint i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp only [hzero,Finset.sum_const_zero]

end WeightedCalderon.GreenSource
end
