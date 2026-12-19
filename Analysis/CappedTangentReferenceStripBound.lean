module

public import CappedTangentReferenceComponent
public import CappedProjectedStripPrimitive

/-! The LITERAL weighted chart tangent primitive retains the strip height.
Actual endpoint convexity supplies the full interval upper band; positive
levels supply the scalar length budget. The true nearby-tangent component
bound is integrated over k..clamp, for every original untruncated state.
No projected component, intervening band or primitive bound is supplied.
One outside constant precedes all caps, amplitudes, levels and states.
Codex AI; actual adjoint/Bochner proof reuse attributed.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_tangent_reference_strip_primitive_bound
    {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (b : EuclideanSpace ℝ (Fin n)→ℝ) (hb : ContDiff ℝ ∞ b)
    (p B Cg D : ℝ) (hp : 1<p) (hCg : 0<Cg) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 →
      ∀ y∈K,∀ (M0 : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n))
        (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (N lo k : ℝ),
      ‖chartGradientMap E y‖≤Cg → ‖M0‖≤Cg →
      ⟪M0 (EuclideanSpace.single i 1),M0 (EuclideanSpace.single j 1)⟫_ℝ=0 →
      ‖r‖≤δ*μ/(2*Cg) → ‖chartGradientMap E y-M0‖≤δ/(2*D) →
      0≤lo → lo≤k → k≤D*μ →
      ‖chartGradientMap E y (r+lo • EuclideanSpace.single j 1)‖≤μ →
      ‖chartGradientMap E y (r+k • EuclideanSpace.single j 1)‖≤μ →
        |∫ t in k..min (max N lo) k,
          cappedUnshiftedChartFlux E p ε L b (y,r+t • EuclideanSpace.single j 1) i|≤
            C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ*(k-min (max N lo) k) := by
  obtain ⟨C,hC,hpoint⟩ := exists_actual_capped_tangent_reference_component_bound
    E hE hEi K hK hKt b hb p B Cg D hp hCg hD
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 y hy M0 r i j N lo k
    hM hM0 horth hr hdiff hlo hlok hk hqlo hqk
  let a0 := min (max N lo) k
  have hloa : lo≤a0 := le_min (le_max_right _ _) hlok
  have hak : a0≤k := min_le_right _ _
  have hfull := norm_affine_state_line_le_between_endpoints
    (chartGradientMap E y r) (chartGradientMap E y (EuclideanSpace.single j 1))
    lo k μ hlok
      (by simpa only [map_add,map_smul] using hqlo)
      (by simpa only [map_add,map_smul] using hqk)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := k) (b := a0)
    (C := C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ)
    (f := fun t : ℝ => cappedUnshiftedChartFlux E p ε L b
      (y,r+t • EuclideanSpace.single j 1) i)
    (fun t ht => by
      have hm : t∈Set.Icc a0 k := by
        have hm : t∈Set.uIcc k a0 := ⟨ht.1.le,ht.2⟩
        rwa [Set.uIcc_comm,Set.uIcc_of_le hak] at hm
      have htk : t∈Set.Icc lo k := ⟨hloa.trans hm.1,hm.2⟩
      have ht0 : 0≤t := hlo.trans htk.1
      have hs : |t|≤D*μ := by rw [abs_of_nonneg ht0];exact htk.2.trans hk
      have hqt : ‖chartGradientMap E y (r+t • EuclideanSpace.single j 1)‖≤μ := by
        simpa only [map_add,map_smul] using hfull t htk
      simpa only [Real.norm_eq_abs] using
        hpoint μ ε L δ hμ hμB hε hL hδ hδ1 y hy M0 r i j t hM hM0 horth hs hr hdiff hqt)
  rw [abs_of_nonpos (sub_nonpos.mpr hak),neg_sub] at hh
  simpa only [Real.norm_eq_abs] using hh

end WeightedCalderon.CriticalRegularity
