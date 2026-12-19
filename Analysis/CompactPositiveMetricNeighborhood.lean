module
public import CompactMetricInterfacePositivity
import Mathlib.Tactic
/-! Actual positive metric neighborhoods and one open parameter tube.
Positivity is proved uniformly on the compact unit sphere; there is no
supplied openness/ellipticity or positive-collar certificate.
Reuse: Mathlib compact tube lemma and finite quadratic-form calculus
(Apache-2.0); normalization follows the preceding local metric tube proof.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Matrix Metric
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_positive_metric_neighborhood
    {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    (K : Set Z) (hK : IsCompact K)
    (A : Z → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A)
    (hSym : ∀ z,(A z).IsSymm) (hPos : ∀ z ∈ K,(A z).PosDef) :
    ∃ U : Set Z,IsOpen U ∧ K ⊆ U ∧ ∀ z ∈ U,(A z).PosDef := by
  let E := EuclideanSpace ℝ (Fin n)
  let Q : Z × E → ℝ := fun z => (A z.1).toQuadraticForm' z.2.ofLp
  have hQ : Continuous Q := by
    dsimp only [Q,E]
    simp only [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply',dotProduct,Matrix.mulVec,Finset.mul_sum]
    fun_prop
  have hPositive : K ×ˢ sphere (0 : E) 1 ⊆ {z | 0 < Q z} := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    have hvNorm : ‖v‖=1 := by
      simpa only [mem_sphere,dist_zero_right] using hv
    have hv0 : v.ofLp ≠ 0 := by
      intro hz
      have hzE : v=0 := WithLp.ofLp_injective 2 hz
      have hn : ‖v‖=0 := norm_eq_zero.mpr hzE
      linarith
    exact (hPos p hp).toQuadraticForm' _ hv0
  obtain ⟨U,V,hU,_hV,hKU,hSV,hUV⟩ := generalized_tube_lemma hK
    (isCompact_sphere (0 : E) 1) (isOpen_lt continuous_const hQ) hPositive
  refine ⟨U,hU,hKU,?_⟩
  intro p hp
  apply Matrix.PosDef.of_toQuadraticForm' (hSym p)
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
  have hh := hUV (show (p,u) ∈ U ×ˢ V from ⟨hp,hSV huS⟩)
  change 0 < (A p).toQuadraticForm' u.ofLp at hh
  have huf : u.ofLp=‖vE‖⁻¹ • v := rfl
  rw [huf,QuadraticMap.map_smul] at hh
  change 0 < ((‖vE‖⁻¹)*(‖vE‖⁻¹)) * (A p).toQuadraticForm' v at hh
  rw [← pow_two] at hh
  by_contra hc
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (le_of_not_gt hc))) hh

theorem exists_open_uniform_positive_metric_tube
    {P : Type*} [TopologicalSpace P] {n : ℕ}
    (K : Set P) (hK : IsCompact K)
    (A : P × ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A)
    (hSym : ∀ z,(A z).IsSymm)
    (hPos : ∀ p ∈ K,(A (p,0)).PosDef) :
    ∃ W : Set P,IsOpen W ∧ K ⊆ W ∧
      ∃ r > 0,∀ p ∈ W,∀ t ∈ closedBall (0 : ℝ) r,(A (p,t)).PosDef := by
  have hPositive : ∀ z ∈ K ×ˢ ({0} : Set ℝ),(A z).PosDef := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have ht0 : t=0 := mem_singleton_iff.mp ht
    subst t
    exact hPos p hp
  obtain ⟨U,hU,hKU,hPU⟩ := exists_positive_metric_neighborhood
    (K ×ˢ ({0} : Set ℝ)) (hK.prod isCompact_singleton) A hA hSym hPositive
  obtain ⟨W,V,hW,hV,hKW,hZero,hWV⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : ℝ))) hU hKU
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV 0 (hZero (mem_singleton 0))
  refine ⟨W,hW,hKW,r/2,by positivity,?_⟩
  intro p hp t ht
  have htV : t ∈ V := by
    apply hrV
    change dist t 0 < r
    change dist t 0 ≤ r/2 at ht
    linarith
  exact hPU (p,t) (hWV ⟨hp,htV⟩)

end WeightedCalderon.InterfaceGluing
