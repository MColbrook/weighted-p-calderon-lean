module

public import NativeVectorPrimitiveCaccioppoli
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

def nativeVectorPrimitiveCutoffBudget {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (α C M βnorm κ : ℝ) (k : Fin n)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) : ℝ :=
  let q : ℝ := ‖testFunctionLpTop (Ω := V) η‖
  let d := fun i : Fin n => ‖partialTestFunctionLpTop (Ω := V) η i‖
  let e := fun i : Fin n => ‖partialTestFunctionLpTop (Ω := V)
    (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k‖
  let D := ∑ i : Fin n,d i
  let B := (n : ℝ)*M
  let K := d k*D+q*(∑ i : Fin n,e i)+βnorm*q*D
  2*((2*C*D+q*B)^2+4*α*(κ+1)*(C*K+q*B*D))+
    2*α^2*(∑ i : Fin n,(d i)^2)*(κ+1)^2

theorem nativeVectorPrimitiveCutoffBudget_nonneg {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {α C M βnorm κ : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hβ : 0 ≤ βnorm) (hκ : -1 ≤ κ) (k : Fin n)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) :
    0 ≤ nativeVectorPrimitiveCutoffBudget (V := V) α C M βnorm κ k η := by
  have hHeight : 0 ≤ κ+1 := by linarith
  dsimp only [nativeVectorPrimitiveCutoffBudget]
  positivity

theorem exists_uniform_vector_primitive_negative_tail_sobolev_measure_bound {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ S : ℝ,0 < S ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ (A : Fin n → Fin n → DerivLp n ∞ V) (α : ℝ), AEUniformlyElliptic A α →
      ∀ (F : Fin n → DerivLp n 2 V) (u : WkpSpaceOn n 1 2 V),
      (∀ v : H10SpaceOn n V,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      ∀ κ : ℝ,-1 ≤ κ → (∀ᵐ x ∂domainMeasure n V,-1 ≤ wkpBaseCoordinateCLM u x) →
      ∀ (H : Fin n → WkpSpaceOn n 1 2 V) (β : DerivLp n ∞ V) (k : Fin n),
      (∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
        wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i)) →
      ∀ C M : ℝ,0 ≤ C → 0 ≤ M →
      (∀ i,∀ᵐ x ∂domainMeasure n V,‖wkpBaseCoordinateCLM (H i) x‖ ≤ C) →
      (∀ j,∀ᵐ x ∂domainMeasure n V,‖F j x‖ ≤ M) →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V),
      let v := cutoffH1ToH10 hV.isOpen η hη (nativeLowerTruncation u κ)
      MemLp (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V) ∧
      α^2*(eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal^2 ≤
        S^2*nativeVectorPrimitiveCutoffBudget (V := V) α C M ‖β‖ κ k η*
          (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < κ} := by
  obtain ⟨S,hS,hSob⟩ := exists_uniform_eLpNorm_le_gradient_on_subdomains
    hWb (Nat.cast_pos.mpr (Fact.out : 0 < n)) hq2 hq
  refine ⟨S,hS,?_⟩
  intro V hV hVW A α hA F u hu κ hκ hlower H β k hRow C M hC hM hH hf η hη
  let T := nativeLowerTruncation u κ
  let v := cutoffH1ToH10 hV.isOpen η hη T
  let e := (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < κ}
  obtain ⟨hmem,hSobv⟩ := hSob V hV.isOpen hVW v
  have hnorm : (eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal ≤
      S*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSobv
    rw [ENNReal.toReal_ofReal (mul_nonneg hS.le (norm_nonneg _))] at hh
    exact hh
  have hEnergy := actual_vector_negative_tail_primitive_gradient_energy A hA F u hu κ hκ hlower
    H β k hRow C M hC hM hH hf η hη
  have hTail := (native_lower_tail_norm_of_lower_bound u κ hκ hlower).2
  have hCut := native_norm_gradient_cutoff_sq_le η hη T
  have hCutα := mul_le_mul_of_nonneg_left hCut (sq_nonneg α)
  have hBaseScaled := mul_le_mul_of_nonneg_left hTail
    (by positivity : 0 ≤ 2*α^2*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2))
  have hGrad : α^2*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖^2 ≤
      nativeVectorPrimitiveCutoffBudget (V := V) α C M ‖β‖ κ k η*e := by
    dsimp only [nativeVectorPrimitiveCutoffBudget]
    dsimp only at hEnergy
    nlinarith only [hCutα,hEnergy,hBaseScaled]
  refine ⟨hmem,?_⟩
  have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm 2) (sq_nonneg α)
  have hFinal := mul_le_mul_of_nonneg_left hGrad (sq_nonneg S)
  nlinarith only [hSq,hFinal]


end WeightedCalderon.CriticalRegularity
