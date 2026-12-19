module
public import ChartFluxExtension
import Mathlib.Tactic
/-! Literal second-coordinate chain rule for genuine differentiable readings.
The derivative is computed from ACTUAL HasFDerivAt hypotheses and actual
Jacobian columns; no arbitrary gradient is integrated. Coefficient/gradient
regularity are discharged separately by smooth geometry and native H2 readers.
Codex AI; Mathlib product/chain/finite sum and actual Euclidean basis reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem actual_gradient_coordinate_second_chain
    (T : E→E) (T' : E→L[ℝ] E)
    (A : Fin n→Fin n→E→ℝ) (DA : Fin n→Fin n→Fin n→E→ℝ)
    (G : Fin n→E→ℝ) (H : Fin n→Fin n→E→ℝ)
    (i : Fin n) (x : E)
    (hT : HasFDerivAt T T' x)
    (hTA : ∀ l j,T' (EuclideanSpace.single j 1) l=A l j x)
    (hA : ∀ k,HasFDerivAt (A k i)
      (∑ j,DA j k i x • EuclideanSpace.proj (𝕜 := ℝ) j) x)
    (hG : ∀ k,HasFDerivAt (G k)
      (∑ l,H k l (T x) • EuclideanSpace.proj (𝕜 := ℝ) l) (T x)) :
    HasFDerivAt
      (fun y => ∑ k,A k i y*G k (T y))
      (∑ j,((∑ k,DA j k i x*G k (T x))+
        ∑ k,A k i x*(∑ l,A l j x*H k l (T x))) •
          EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  classical
  have hProj (j : Fin n) (v : E) : (EuclideanSpace.proj (𝕜 := ℝ) j) v=v j := rfl
  let D : E→L[ℝ] ℝ := ∑ k,(
    (A k i x) • ((∑ l,H k l (T x) • EuclideanSpace.proj (𝕜 := ℝ) l).comp T')+
      (G k (T x)) • (∑ j,DA j k i x • EuclideanSpace.proj (𝕜 := ℝ) j))
  have hD : HasFDerivAt (fun y => ∑ k,A k i y*G k (T y)) D x := by
    simpa only [Pi.mul_apply,Function.comp_apply] using
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hA k).mul ((hG k).comp x hT)))
  have hBasis (j : Fin n) :
      D (EuclideanSpace.single j 1)=
        (∑ k,DA j k i x*G k (T x))+
          ∑ k,A k i x*(∑ l,A l j x*H k l (T x)) := by
    simp only [D,ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      hProj,smul_eq_mul,hTA]
    simp
    rw [Finset.sum_add_distrib,add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      ring
    · apply Finset.sum_congr rfl
      intro k hk
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      ring
  convert hD using 1
  ext v
  have hv := EuclideanSpace.map_eq_sum_smul_single D v
  rw [hv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    hProj,smul_eq_mul,hBasis]
  apply Finset.sum_congr rfl
  intro j hj
  ring
end WeightedCalderon.CriticalRegularity
