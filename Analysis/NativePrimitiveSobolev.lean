module

public import NativePrimitiveCaccioppoli
public import NativeEnergySobolev

/-!
# Actual negative-tail Sobolev gain from bounded flux primitives

The genuine original weak equation and actual H1 flux primitives give
negative-tail gradient energy without a matrix upper bound. The genuine
compact cutoff gradient formula and native zero-boundary Sobolev theorem
construct the higher Lq class and its literal measure estimate. The
Sobolev constant precedes every subdomain in one fixed bounded set.
Reuse: pinned PDEAtlas actual native Sobolev inequality and cutoff formula.
New proof and exact budget: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

def nativePrimitiveCutoffBudget {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (α C M βnorm κ : ℝ) (k : Fin n)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) : ℝ :=
  2*(4*C^2*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
    2*α*(M*(κ+1)*‖testFunctionLpTop (Ω := V) η‖^2+2*C*(κ+1)*
      (‖partialTestFunctionLpTop (Ω := V) η k‖*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖)+
        ‖testFunctionLpTop (Ω := V) η‖*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V)
          (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k‖)+
        βnorm*‖testFunctionLpTop (Ω := V) η‖*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖))))+
      2*α^2*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2)*(κ+1)^2

theorem nativePrimitiveCutoffBudget_nonneg {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {α C M βnorm κ : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hβ : 0 ≤ βnorm) (hκ : -1 ≤ κ) (k : Fin n)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) :
    0 ≤ nativePrimitiveCutoffBudget (V := V) α C M βnorm κ k η := by
  have hHeight : 0 ≤ κ+1 := by linarith
  dsimp only [nativePrimitiveCutoffBudget]
  positivity

theorem exists_uniform_primitive_negative_tail_sobolev_measure_bound {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ S : ℝ,0 < S ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ (A : Fin n → Fin n → DerivLp n ∞ V) (α : ℝ), AEUniformlyElliptic A α →
      ∀ (f : DerivLp n 2 V) (u : WkpSpaceOn n 1 2 V),IsInteriorWeakDivergenceSolution A f u →
      ∀ κ : ℝ,-1 ≤ κ → (∀ᵐ x ∂domainMeasure n V,-1 ≤ wkpBaseCoordinateCLM u x) →
      ∀ (H : Fin n → WkpSpaceOn n 1 2 V) (β : DerivLp n ∞ V) (k : Fin n),
      (∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
        wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i)) →
      ∀ C M : ℝ,0 ≤ C → 0 ≤ M →
      (∀ i,∀ᵐ x ∂domainMeasure n V,‖wkpBaseCoordinateCLM (H i) x‖ ≤ C) →
      (∀ᵐ x ∂domainMeasure n V,‖f x‖ ≤ M) →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V),
      let v := cutoffH1ToH10 hV.isOpen η hη (nativeLowerTruncation u κ)
      MemLp (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V) ∧
      α^2*(eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal^2 ≤
        S^2*nativePrimitiveCutoffBudget (V := V) α C M ‖β‖ κ k η*
          (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < κ} := by
  obtain ⟨S,hS,hSob⟩ := exists_uniform_eLpNorm_le_gradient_on_subdomains
    hWb (Nat.cast_pos.mpr (Fact.out : 0 < n)) hq2 hq
  refine ⟨S,hS,?_⟩
  intro V hV hVW A α hA f u hu κ hκ hlower H β k hRow C M hC hM hH hf η hη
  let T := nativeLowerTruncation u κ
  let v := cutoffH1ToH10 hV.isOpen η hη T
  let e := (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < κ}
  obtain ⟨hmem,hSobv⟩ := hSob V hV.isOpen hVW v
  have hnorm : (eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal ≤
      S*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSobv
    rw [ENNReal.toReal_ofReal (mul_nonneg hS.le (norm_nonneg _))] at hh
    exact hh
  have hEnergy := native_negative_tail_primitive_gradient_energy_le_measure A hA f u hu κ hκ hlower
    H β k hRow C M hC hM hH hf η hη
  have hTail := (native_lower_tail_norm_of_lower_bound u κ hκ hlower).2
  have hCut := native_norm_gradient_cutoff_sq_le η hη T
  have hCutα := mul_le_mul_of_nonneg_left hCut (sq_nonneg α)
  have hBaseScaled := mul_le_mul_of_nonneg_left hTail
    (by positivity : 0 ≤ 2*α^2*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2))
  have hGrad : α^2*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖^2 ≤
      nativePrimitiveCutoffBudget (V := V) α C M ‖β‖ κ k η*e := by
    dsimp only [nativePrimitiveCutoffBudget]
    dsimp only at hEnergy
    nlinarith only [hCutα,hEnergy,hBaseScaled]
  refine ⟨hmem,?_⟩
  have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm 2) (sq_nonneg α)
  have hFinal := mul_le_mul_of_nonneg_left hGrad (sq_nonneg S)
  nlinarith only [hSq,hFinal]


end WeightedCalderon.CriticalRegularity
