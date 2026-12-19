module

public import GraphTrace

/-!
# Actual representative zero-trace functions belong to the closed graph

This is the reverse bridge to `GraphTrace`: an actual simultaneous smooth
Lp approximation of the value and the gradient produces an element of the
actual graph closure, with the prescribed representatives a.e. Riesz isometry
transports the gradient approximation to the actual derivative component.
No graph membership, trace theorem or existence conclusion is postulated.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

theorem tendsto_Lp_of_eLpNorm {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ν : Measure α} {P : ℝ≥0∞} [Fact (1 ≤ P)]
    (Fseq : ℕ → Lp F P ν) (F₀ : Lp F P ν)
    (h : Tendsto (fun k => eLpNorm (fun x => Fseq k x - F₀ x) P ν) atTop (𝓝 0)) :
    Tendsto Fseq atTop (𝓝 F₀) := by
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := h.eventually (eventually_lt_nhds hε)
  filter_upwards [hsmall] with k hk
  have heq : edist (Fseq k) F₀ = eLpNorm (fun x => Fseq k x - F₀ x) P ν := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    exact Eventually.of_forall (fun x => by simp only [Pi.sub_apply])
  rw [heq]
  exact hk

variable {n : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- A representative in the actual zero-trace approximation model determines
an actual element of the genuine closed test graph, with both a.e. identities. -/
theorem hasZeroTrace_exists_graph (hp : 1 < p) {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) (hz : HasZeroTrace Ω p u g) :
    ∃ U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n)),
      graphValue U =ᵐ[domainMeasure Ω] u ∧ graphGradient U =ᵐ[domainMeasure Ω] g := by
  obtain ⟨φ, hφu, hφg⟩ := hz
  have huLp : MemLp u (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) := hu.value_memLp
  have hgLp : MemLp g (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) := hu.gradient_memLp
  let ψ : ℕ → testFunctionsNormed (Ω : Set (Space n)) :=
    fun k => ⟨φ k, (φ k).contDiff, (φ k).hasCompactSupport, (φ k).tsupport_subset⟩
  let f : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) := huLp.toLp u
  let R : Lp (StrongDual ℝ (Space n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) :=
    (InnerProductSpace.toDual ℝ (Space n)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) (hgLp.toLp g)
  let X : W1pGraph (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n)) :=
    W1pGraph.mk f R
  have hfc : (f : Space n → ℝ) =ᵐ[volume.restrict (Ω : Set (Space n))] u := huLp.coeFn_toLp
  have hRc : (R : Space n → StrongDual ℝ (Space n)) =ᵐ[
      volume.restrict (Ω : Set (Space n))] fun x => InnerProductSpace.toDual ℝ (Space n) (g x) := by
    have hc := ContinuousLinearMap.coeFn_compLpL
      (InnerProductSpace.toDual ℝ (Space n)).toContinuousLinearEquiv.toContinuousLinearMap (hgLp.toLp g)
    filter_upwards [hc, hgLp.coeFn_toLp] with x hx hgx
    rw [hx, hgx]
    rfl
  have hgradφ (k : ℕ) : MemLp (gradient (φ k : Space n → ℝ)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Space n))) :=
    (Lp.memLp _).ae_eq (coeFn_fullVectorGradient_testGraph (p := p) (ψ k))
  have hfnEq (k : ℕ) :
      eLpNorm (fun x => W1pGraph.fnL (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume
        (Ω : Set (Space n)) (ψ k)) x - f x) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Space n))) =
      eLpNorm (fun x => φ k x - u x) (ENNReal.ofReal p) (domainMeasure Ω) := by
    apply eLpNorm_congr_ae
    filter_upwards [W1pGraph.coeFn_fnL_testGraphₗ (p := ENNReal.ofReal p) (μ := volume) (ψ k), hfc]
      with x hx hux
    rw [hx, hux]
  have hgrEq (k : ℕ) :
      eLpNorm (fun x => W1pGraph.gradL (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume
        (Ω : Set (Space n)) (ψ k)) x - R x) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Space n))) =
      eLpNorm (fun x => gradient (φ k : Space n → ℝ) x - g x)
        (ENNReal.ofReal p) (domainMeasure Ω) := by
    apply eLpNorm_congr_norm_ae
      ((Lp.memLp _).aestronglyMeasurable.sub (Lp.memLp R).aestronglyMeasurable)
      ((hgradφ k).aestronglyMeasurable.sub hgLp.aestronglyMeasurable)
    filter_upwards [W1pGraph.coeFn_gradL_testGraphₗ (p := ENNReal.ofReal p) (μ := volume) (ψ k), hRc]
      with x hx hRx
    simp only [Pi.sub_apply]
    rw [hx, hRx]
    calc
      ‖fderiv ℝ (φ k : Space n → ℝ) x - InnerProductSpace.toDual ℝ (Space n) (g x)‖ =
          ‖(InnerProductSpace.toDual ℝ (Space n)).symm
            (fderiv ℝ (φ k : Space n → ℝ) x - InnerProductSpace.toDual ℝ (Space n) (g x))‖ :=
        ((InnerProductSpace.toDual ℝ (Space n)).symm.norm_map _).symm
      _ = ‖gradient (φ k : Space n → ℝ) x - g x‖ := by
        rw [map_sub, (InnerProductSpace.toDual ℝ (Space n)).symm_apply_apply]
        rfl
  have hfn : Tendsto (fun k => W1pGraph.fnL (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume
      (Ω : Set (Space n)) (ψ k))) atTop (𝓝 f) := by
    apply tendsto_Lp_of_eLpNorm
    simp_rw [hfnEq]
    exact hφu
  have hgr : Tendsto (fun k => W1pGraph.gradL (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume
      (Ω : Set (Space n)) (ψ k))) atTop (𝓝 R) := by
    apply tendsto_Lp_of_eLpNorm
    simp_rw [hgrEq]
    exact hφg
  have hprod := hfn.prodMk_nhds hgr
  have hfull := (WithLp.prod_continuous_toLp (p := ENNReal.ofReal p)
    (α := Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))))
    (β := Lp (StrongDual ℝ (Space n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))))
      |>.tendsto (f, R)).comp hprod
  have hfull' : Tendsto (fun k => W1pGraph.testGraphₗ (ENNReal.ofReal p) volume
      (Ω : Set (Space n)) (ψ k)) atTop (𝓝 X) := by
    convert hfull using 1
    · funext k
      rfl
    · rfl
  have hcl : X ∈ closure (LinearMap.range (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume
      (Ω : Set (Space n))) : Set (W1pGraph (ENNReal.ofReal p) volume (Ω : Set (Space n)))) :=
    isClosed_closure.mem_of_tendsto hfull'
      (Eventually.of_forall (fun k => subset_closure ⟨ψ k, rfl⟩))
  let U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n)) := ⟨X, hcl⟩
  refine ⟨U, ?_, ?_⟩
  · change (f : Space n → ℝ) =ᵐ[domainMeasure Ω] u
    exact hfc
  · have hc := DirichletGraph.coeFn_vectorGradient U
    change (DirichletGraph.vectorGradient U : Space n → Space n) =ᵐ[domainMeasure Ω]
      (fun x => PLap.dualE (Space n) (R x)) at hc
    filter_upwards [hc, hRc] with x hx hRx
    change (DirichletGraph.vectorGradient U : Space n → Space n) x = g x
    rw [hx, hRx]
    change (InnerProductSpace.toDual ℝ (Space n)).symm
      (InnerProductSpace.toDual ℝ (Space n) (g x)) = g x
    exact (InnerProductSpace.toDual ℝ (Space n)).symm_apply_apply _

end WeightedCalderon.WeakProblem

end
