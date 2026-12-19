module

public import WeakDirichletWellposed

/-!
# Actual scalar operations for weak Sobolev representatives

The distributional identity and actual simultaneous zero-trace closure
are preserved by scalar multiplication. These elementary bridges are used
to identify the actual weak-solution energy with the reduced Sobolev cost.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

theorem scale_hasWeakGradient {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    {u : Space n → ℝ} {g : Space n → Space n} (c : ℝ) (hu : HasWeakGradient Ω u g) :
    HasWeakGradient Ω (fun x => c * u x) (fun x => c • g x) := by
  intro φ v
  obtain ⟨hiu, hig, heq⟩ := hu φ v
  have hleft : (fun x => (c * u x) * fderiv ℝ (φ : Space n → ℝ) x v) =
      (fun x => c * (u x * fderiv ℝ (φ : Space n → ℝ) x v)) := by funext x; ring
  have hright : (fun x => ⟪c • g x, v⟫_ℝ * φ x) =
      (fun x => c * (⟪g x, v⟫_ℝ * φ x)) := by
    funext x
    rw [real_inner_smul_left]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hleft]
    exact hiu.const_mul c
  · rw [hright]
    exact hig.const_mul c
  · rw [hleft, hright, integral_const_mul, integral_const_mul, heq]
    ring

theorem scale_memW1p {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    {u : Space n → ℝ} {g : Space n → Space n} (c : ℝ) (hu : MemW1p Ω p u g) :
    MemW1p Ω p (fun x => c * u x) (fun x => c • g x) :=
  ⟨hu.value_memLp.const_mul c, hu.gradient_memLp.const_smul c, scale_hasWeakGradient c hu.weakGradient⟩

variable {n : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem scale_hasZeroTrace (c : ℝ) (hp : 1 < p) {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) (hz : HasZeroTrace Ω p u g) :
    HasZeroTrace Ω p (fun x => c * u x) (fun x => c • g x) := by
  obtain ⟨U, hUu, hUg⟩ := hasZeroTrace_exists_graph hp hu hz
  have hval : graphValue (c • U) =ᵐ[domainMeasure Ω] (fun x => c * u x) := by
    change (W1p0.fnL (c • U) : Space n → ℝ) =ᵐ[domainMeasure Ω] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (W1p0.fnL U), hUu] with x hx hux
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    rw [hx]
    change c * graphValue U x = c * u x
    rw [hux]
  have hgrad : graphGradient (c • U) =ᵐ[domainMeasure Ω] (fun x => c • g x) := by
    change (DirichletGraph.vectorGradient (c • U) : Space n → Space n) =ᵐ[domainMeasure Ω] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (DirichletGraph.vectorGradient U), hUg] with x hx hgx
    simp only [Pi.smul_apply] at hx
    rw [hx]
    change c • graphGradient U x = c • g x
    rw [hgx]
  exact hasZeroTrace_congr_ae hval hgrad (graph_hasZeroTrace hp (c • U))

theorem sameTrace_add_scaled_graph (hp : 1 < p) (t : ℝ)
    (u H : Space n → ℝ) (g h : Space n → Space n)
    (U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n))) :
    SameTrace Ω p (fun x => u x + t * (H x + graphValue U x)) (fun x => u x + t * H x)
      (fun x => g x + t • (h x + graphGradient U x)) (fun x => g x + t • h x) := by
  have hz := scale_hasZeroTrace t hp (graph_memW1p hp U) (graph_hasZeroTrace hp U)
  apply hasZeroTrace_congr_ae (g := fun x => t • graphGradient U x)
    (u := fun x => t * graphValue U x) ?_ ?_ hz
  · exact Eventually.of_forall fun x => by ring
  · exact Eventually.of_forall fun x => by
      change t • graphGradient U x = (g x + t • (h x + graphGradient U x)) - (g x + t • h x)
      rw [smul_add]
      abel

end WeightedCalderon.WeakProblem

end
