module

public import CappedChartStructuralBounds
public import ChartMatrixEquation

/-! Actual source representative transport and relative chart coefficient bounds.
A real inverse-chart quasi-measure-preserving map transports arbitrary AE
source predicates. Only target points in the actual halfspace domain are
used; no AE representative is evaluated at the boundary. The true B=DJcap(g)
and literal Piola representative identities yield actual native coefficient
ellipticity/entry caps on the displayed attained annulus, with constants
before ALL amplitudes, regularizations, source fields and native matrices.
No global matrix repair/PDE, gradient band or numerical budget is assumed.
The operational source constructor already CONSTRUCTS these representative
identities; their later source-only assembly remains separate.
Reuse the attributed actual inverse-chart QMP proof in ChartMatrixFlux;
PDEAtlas Team Apache-2.0 chartOnOmega and actual QMP, plus Mathlib AE filters.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.GraphSpace.BoundaryRegularity SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_inverse_chart_source_predicate_ae {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (P : EuclideanSpace ℝ (Fin n) → Prop) (hP : ∀ᵐ x ∂domainMeasure n Ω,P x) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (A.chart a).target →
      P ((A.chart a).symm y) := by
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hs : E.source ⊆ Ω := fun x hx => hx.2
  have hlocal : ∀ᵐ y ∂domainMeasure n E.target,P ((A.chart a).symm y) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a)).ae
        (ae_restrict_of_ae_restrict_of_subset hs hP)
  have himp := (ae_restrict_iff' E.open_target.measurableSet).mp hlocal
  filter_upwards [ae_restrict_of_ae himp,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hy hyupper hyt
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨hyt,hyupper⟩
  exact hy hyE

 theorem exists_actual_relative_chart_coefficient_bounds {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ (A.chart a).target)
    (p θ N : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ α C : ℝ,0 < α ∧ 0 < C ∧
      ∀ μ ε L : ℝ,0 < μ → μ ≤ N → 0 < ε → 1 ≤ L →
      ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (B : Fin n → Fin n → DerivLp n ∞ Ω)
        (Ct : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n)),
      (∀ i j,(B i j : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        fun x => jacobianMatrix (cappedRegularizedFlux p 1 ε L) (g x) i j) →
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (A.chart a).target →∀ i j,
        Ct i j y=physicalPiolaMatrix (A.chart a) B y i j) →
      ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →
        θ*μ ≤ ‖g ((A.chart a).symm y)‖ → ‖g ((A.chart a).symm y)‖ ≤ μ →
          MatrixEllipticLowerBound (fun i j => Ct i j y) (α*((ε+μ^2)^((p-2)/2))) ∧
          ∀ i j : Fin n,|Ct i j y| ≤ C*((ε+μ^2)^((p-2)/2)) := by
  obtain ⟨α,C,hα,hC,hbounds⟩ :=
    exists_actual_compact_capped_Piola_relative_bounds (A.chart a)
      (A.chart_contDiff a) (A.chart_symm_contDiff a) K hK hKt p θ N hp hθ hθ1
  refine ⟨α,C,hα,hC,?_⟩
  intro μ ε L hμ hμN hε hL g B Ct hB hCt
  have hBAll : ∀ᵐ x ∂domainMeasure n Ω,∀ i j,
      B i j x=jacobianMatrix (cappedRegularizedFlux p 1 ε L) (g x) i j :=
    ae_all_iff.2 (fun i => ae_all_iff.2 (hB i))
  have hBinv := actual_inverse_chart_source_predicate_ae A a
    (fun x => ∀ i j,B i j x=jacobianMatrix (cappedRegularizedFlux p 1 ε L) (g x) i j) hBAll
  filter_upwards [hBinv,hCt] with y hBy hCty hy hlow hhigh
  have ht := hbounds μ ε L hμ hμN hε hL B (g ((A.chart a).symm y)) y hy hlow hhigh (hBy (hKt hy))
  have heq : (fun i j => Ct i j y)=physicalPiolaMatrix (A.chart a) B y :=
    funext fun i => funext fun j => hCty (hKt hy) i j
  constructor
  · rw [heq]
    exact ht.1
  · intro i j
    rw [hCty (hKt hy) i j]
    exact ht.2 i j

 theorem actual_chart_matrix_symmetric_ae {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (B : Fin n → Fin n → DerivLp n ∞ Ω)
    (Ct : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n))
    (hB : ∀ᵐ x ∂domainMeasure n Ω,∀ i j,B i j x=B j i x)
    (hCt : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (A.chart a).target →∀ i j,
      Ct i j y=physicalPiolaMatrix (A.chart a) B y i j) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (A.chart a).target →∀ i j,Ct i j y=Ct j i y := by
  have hBinv := actual_inverse_chart_source_predicate_ae A a
    (fun x => ∀ i j,B i j x=B j i x) hB
  filter_upwards [hBinv,hCt] with y hBy hCy hy i j
  rw [hCy hy i j,hCy hy j i]
  exact physicalPiolaMatrix_symmetric (A.chart a) B y (hBy hy) i j

end WeightedCalderon.CriticalRegularity
