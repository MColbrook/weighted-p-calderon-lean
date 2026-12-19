module

public import WeakDirichletExistence

/-!
# Actual original weak equations and quotient traces follow genuine AE representatives

The true weak-gradient identities, integrability, all W0p variational tests
and the actual smooth-test trace approximation transfer under AE equality
of both value and gradient. Thus the constructed interior classical
representative is an actual original weak Dirichlet solution, not only
an auxiliary pointwise field. No solution or trace certificate is assumed
for the new representative.
Author: Codex AI; reused actual original weak/trace
model and Mathlib AE integrability and integral congruence.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter WeakProblem
open scoped ENNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem original_weak_gradient_congr_ae {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {u v : Space n → ℝ} {g h : Space n → Space n}
    (huv : u =ᵐ[domainMeasure Ω] v) (hgh : g =ᵐ[domainMeasure Ω] h)
    (hu : HasWeakGradient Ω u g) : HasWeakGradient Ω v h := by
  intro φ w
  obtain ⟨hi,hj,heq⟩ := hu φ w
  have hI : (fun x => u x*fderiv ℝ (φ : Space n → ℝ) x w) =ᵐ[domainMeasure Ω]
      fun x => v x*fderiv ℝ (φ : Space n → ℝ) x w := by
    filter_upwards [huv] with x hx
    rw [hx]
  have hJ : (fun x => ⟪g x,w⟫_ℝ * φ x) =ᵐ[domainMeasure Ω] fun x => ⟪h x,w⟫_ℝ * φ x := by
    filter_upwards [hgh] with x hx
    rw [hx]
  exact ⟨hi.congr hI,hj.congr hJ,(integral_congr_ae hI).symm.trans
    (heq.trans (congrArg Neg.neg (integral_congr_ae hJ)))⟩

theorem original_memW1p_congr_ae {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ} {u v : Space n → ℝ} {g h : Space n → Space n}
    (huv : u =ᵐ[domainMeasure Ω] v) (hgh : g =ᵐ[domainMeasure Ω] h)
    (hu : MemW1p Ω p u g) : MemW1p Ω p v h :=
  ⟨(show MemLp v (ENNReal.ofReal p) (domainMeasure Ω) from (by
    change eLpNorm v (ENNReal.ofReal p) (domainMeasure Ω) < (⊤ : ENNReal)
    rw [← eLpNorm_congr_ae huv]
    exact hu.value_memLp)),(show MemLp h (ENNReal.ofReal p) (domainMeasure Ω) from (by
    change eLpNorm h (ENNReal.ofReal p) (domainMeasure Ω) < (⊤ : ENNReal)
    rw [← eLpNorm_congr_ae hgh]
    exact hu.gradient_memLp)),original_weak_gradient_congr_ae huv hgh hu.weakGradient⟩

theorem original_weak_solution_congr_ae {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ} {γ u v : Space n → ℝ} {g h : Space n → Space n}
    (huv : u =ᵐ[domainMeasure Ω] v) (hgh : g =ᵐ[domainMeasure Ω] h)
    (hu : IsWeakSolution Ω p γ u g) : IsWeakSolution Ω p γ v h := by
  refine ⟨hu.1,original_memW1p_congr_ae huv hgh hu.2.1,?_⟩
  intro φ q hφ htrace
  obtain ⟨hi,hz⟩ := hu.2.2 φ q hφ htrace
  have heq : fluxPairDensity p γ g q =ᵐ[domainMeasure Ω] fluxPairDensity p γ h q := by
    filter_upwards [hgh] with x hx
    simp only [fluxPairDensity,hx]
  exact ⟨hi.congr heq,(integral_congr_ae heq).symm.trans hz⟩

theorem original_sameTrace_congr_ae {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ} {u v f : Space n → ℝ} {g h q : Space n → Space n}
    (huv : u =ᵐ[domainMeasure Ω] v) (hgh : g =ᵐ[domainMeasure Ω] h)
    (ht : SameTrace Ω p u f g q) : SameTrace Ω p v f h q := by
  apply hasZeroTrace_congr_ae (g := fun x => g x-q x) (h := fun x => h x-q x) (u := fun x => u x-f x)
    (v := fun x => v x-f x) ?_ ?_ ht
  · filter_upwards [huv] with x hx
    rw [hx]
  · filter_upwards [hgh] with x hx
    rw [hx]


end WeightedCalderon.CriticalRegularity
