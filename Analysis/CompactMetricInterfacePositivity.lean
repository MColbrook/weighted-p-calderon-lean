module
public import Proof.CalderonN.GeodesicFlow
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
/-! A common positive transverse width from actual continuous symmetric
matrix fields and positive interface values on a compact parameter set.
No positive collar or ellipticity-budget certificate is supplied.
This is the positivity step for manuscript4.2, before physical collar assembly.
Reuse: OpenAICalderon GeodesicFlow's actual compact zero-slice tube
(BSD-3-Clause) and Mathlib compact spheres/quadratic forms (Apache-2.0).
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Matrix Metric CalderonN
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_positive_metric_tube
    {P : Type*} [TopologicalSpace P] {n : ℕ}
    (K : Set P) (hK : IsCompact K)
    (A : P × ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A)
    (hSym : ∀ z,(A z).IsSymm)
    (hPos : ∀ p ∈ K,(A (p,0)).PosDef) :
    ∃ r > 0,∀ p ∈ K,∀ t ∈ closedBall (0 : ℝ) r,(A (p,t)).PosDef := by
  let E := EuclideanSpace ℝ (Fin n)
  let C : Set (P × E) := K ×ˢ sphere (0 : E) 1
  let Q : (P × E) × ℝ → ℝ :=
    fun z => (A (z.1.1,z.2)).toQuadraticForm' z.1.2.ofLp
  have hC : IsCompact C := hK.prod (isCompact_sphere (0 : E) 1)
  have hQ : Continuous Q := by
    dsimp only [Q,E]
    simp only [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply',dotProduct,Matrix.mulVec,Finset.mul_sum]
    fun_prop
  have hZero : C ×ˢ ({0} : Set ℝ) ⊆ {z | 0 < Q z} := by
    rintro ⟨⟨p,v⟩,t⟩ ⟨⟨hp,hv⟩,ht⟩
    have ht0 : t=0 := mem_singleton_iff.mp ht
    subst t
    have hvNorm : ‖v‖=1 := by simpa only [mem_sphere,dist_zero_right] using hv
    have hv0 : v.ofLp ≠ 0 := by
      intro hz
      have hzE : v=0 := WithLp.ofLp_injective 2 hz
      have hn : ‖v‖=0 := norm_eq_zero.mpr hzE
      linarith
    exact (hPos p hp).toQuadraticForm' _ hv0
  obtain ⟨r,hr,hTube⟩ := exists_closedBall_of_compact_zeroSlice hC
    (isOpen_lt continuous_const hQ) hZero
  refine ⟨r,hr,?_⟩
  intro p hp t ht
  apply Matrix.PosDef.of_toQuadraticForm' (hSym (p,t))
  intro v hv
  let vE : E := WithLp.toLp 2 v
  have hvE : vE ≠ 0 := by
    intro hz
    apply hv
    exact congrArg WithLp.ofLp hz
  have hnorm : ‖vE‖ ≠ 0 := norm_ne_zero_iff.mpr hvE
  let u : E := ‖vE‖⁻¹ • vE
  have hu : ‖u‖=1 := by
    dsimp only [u]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm]
  have huS : u ∈ sphere (0 : E) 1 := by
    simpa only [mem_sphere,dist_zero_right] using hu
  have hh := hTube (show ((p,u),t) ∈ C ×ˢ closedBall (0 : ℝ) r from ⟨⟨hp,huS⟩,ht⟩)
  change 0 < (A (p,t)).toQuadraticForm' u.ofLp at hh
  have huf : u.ofLp=‖vE‖⁻¹ • v := rfl
  rw [huf,QuadraticMap.map_smul] at hh
  change 0 < ((‖vE‖⁻¹)*(‖vE‖⁻¹)) * (A (p,t)).toQuadraticForm' v at hh
  rw [← pow_two] at hh
  by_contra hc
  have hn : (A (p,t)).toQuadraticForm' v ≤ 0 := le_of_not_gt hc
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn)) hh

end WeightedCalderon.InterfaceGluing
