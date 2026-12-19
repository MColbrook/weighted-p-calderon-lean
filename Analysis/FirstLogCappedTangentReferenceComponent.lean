module

public import BoundaryTangentFluxComponent
public import FirstLogCompactChartWeightJet
public import CappedTangentReferenceComponent

/-! Uniform actual tangent reference flux component with pointwise first-log budgets only. Exact source coordinate, nearby-tangent geometry and real delta^min(1,p-1) factor retained; no projected-component certificate or outside budget. Attributed CappedTangentReferenceComponent scalar adjoint proof. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_tangent_reference_component_bound
    {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B Cg D : ℝ) (hp : 1<p) (hCg : 0<Cg) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 →
      ∀ y∈K,|b (E.symm y)|≤J0 → ‖gradient b (E.symm y)‖≤J1 →
      ∀ (M0 : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n))
        (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (s : ℝ),
      ‖chartGradientMap E y‖≤Cg → ‖M0‖≤Cg →
      ⟪M0 (EuclideanSpace.single i 1),M0 (EuclideanSpace.single j 1)⟫_ℝ=0 →
      |s|≤D*μ → ‖r‖≤δ*μ/(2*Cg) → ‖chartGradientMap E y-M0‖≤δ/(2*D) →
      ‖chartGradientMap E y (r+s • EuclideanSpace.single j 1)‖≤μ →
        |cappedUnshiftedChartFlux E p ε L b (y,r+s • EuclideanSpace.single j 1) i|≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ := by
  obtain ⟨Cp,hCp,hpoint⟩ :=
    exists_uniform_nearby_tangent_capped_flux_component_bound
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))
      p B Cg D hp hCg hD
  obtain ⟨BW,hBW,hWeight⟩ := exists_first_log_compact_chart_weight_jet_bound E
    (hE.of_le (by norm_num)) hEi K hK hKt J0 J1 hJ1
  refine ⟨BW*Cp,mul_pos hBW hCp,?_⟩
  intro b hb μ ε L δ hμ hμB hε hL hδ hδ1 y hy hb0 hb1 M0 r i j s hM hM0 horth hs hr hdiff hq
  have hui : ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))‖≤1 := by
    simp only [EuclideanSpace.single,PiLp.norm_single,norm_one,le_refl]
  have hwj : ‖(EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))‖≤1 := by
    simp only [EuclideanSpace.single,PiLp.norm_single,norm_one,le_refl]
  have hpnt := hpoint μ ε L δ hμ hμB hε hL hδ hδ1
    (chartGradientMap E y) M0 r (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      s hui hwj hM hM0 horth hs hr hdiff hq
  have hW : |cappedChartWeight E b y|≤BW := by
    simpa only [Real.norm_eq_abs] using (hWeight b (hb.of_le (by simp)) y hy hb0 hb1).1
  rw [cappedUnshiftedChartFlux_coordinate_eq_inner,abs_mul]
  have hh := mul_le_mul hW hpnt (abs_nonneg _) hBW.le
  nlinarith only [hh]

end WeightedCalderon.CriticalRegularity
