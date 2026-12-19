module

public import WeakSolutionCoefficientNeighborhood
public import BregmanConvergenceInMeasure

/-! Actual gradient convergence in measure under uniform coefficient convergence.
The reference is an actual weak Dirichlet solution with its true continuous
weak-gradient representative on the compact physical closure. Every perturbed
state is merely an actual weak solution with the SAME actual trace. No
perturbed gradient bound, Holder continuity, C1 convergence or stability
certificate is supplied. Finite measure and all positive coefficient/error
constants are constructed from the source domain/weight.
Author: Codex AI primary Codex AI. Actual weak variational/Bregman and
Mathlib compactness/finite-measure/filter tools retain attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {n : ℕ} {ι : Type*}

theorem actual_weakDirichlet_gradients_tendstoInMeasure
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    {p : ℝ} {γ u : Space n → ℝ} {g : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g)
    (hg : ContinuousOn g (closure (D.carrier : Set (Space n))))
    (κ : ι → Space n → ℝ) (U : ι → Space n → ℝ)
    (G : ι → Space n → Space n) (δ : ι → ℝ) (l : Filter ι)
    (hκm : ∀ i,AEStronglyMeasurable (κ i) (domainMeasure D.carrier))
    (hU : ∀ i,IsWeakSolution D.carrier p (κ i) (U i) (G i))
    (htrace : ∀ i,SameTrace D.carrier p (U i) u (G i) g)
    (hδ : ∀ i,0 ≤ δ i) (hδ0 : Tendsto δ l (𝓝 0))
    (hclose : ∀ i,∀ᵐ x ∂domainMeasure D.carrier,|κ i x-γ x| ≤ δ i) :
    TendstoInMeasure (domainMeasure D.carrier) G l g := by
  letI : NeZero n := ⟨by omega⟩
  have hμfinite : (volume : Measure (Space n)) (D.carrier : Set (Space n)) < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure)
      D.bounded.isCompact_closure.measure_lt_top
  letI : IsFiniteMeasure (domainMeasure D.carrier) := ⟨by
    simpa only [domainMeasure,Measure.restrict_apply_univ] using hμfinite⟩
  obtain ⟨c,hc,hfloor⟩ := hγ.lower_bound_on_closure D
  obtain ⟨C,hC,hupper⟩ := hγ.bounded_on_closure D
  obtain ⟨N,hNbound⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn hg
  let N0 : ℝ := max 0 N
  have hN0 : 0 ≤ N0 := le_max_left _ _
  have hgBound : ∀ᵐ x ∂domainMeasure D.carrier,‖g x‖ ≤ N0 := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (hNbound x (subset_closure hx)).trans (le_max_right _ _)
  have hγfloor : ∀ᵐ x ∂domainMeasure D.carrier,c ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hfloor x (subset_closure hx)
  have hγb : ∀ᵐ x ∂domainMeasure D.carrier,|γ x| ≤ C := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hupper x (subset_closure hx)
  have hi (i : ι) : Integrable
      (fun x => WeightedCalderon.bregmanGap p (γ x) (G i x) (g x))
      (domainMeasure D.carrier) :=
    (weakSolution_integral_bregman (C := C) hu (hU i).2.1 (htrace i)
      hγ.aestronglyMeasurable hγb).1
  let error : ι → ℝ := fun i =>
    ∫ x, WeightedCalderon.bregmanGap p (γ x) (G i x) (g x) ∂domainMeasure D.carrier
  have hnon (i : ι) : 0 ≤ error i := by
    apply integral_nonneg_of_ae
    filter_upwards [hγfloor] with x hx
    exact WeightedCalderon.bregmanGap_nonneg p (γ x) hu.1
      (lt_of_lt_of_le hc hx) (G i x) (g x)
  obtain ⟨r,K,hr,hK,hcontrol⟩ :=
    exists_actual_weight_neighborhood_with_bregman_control D hn hγ hu
  have hsmall : ∀ᶠ i in l,δ i ≤ r :=
    (hδ0.eventually (gt_mem_nhds hr)).mono (fun _ hx => hx.le)
  have hbound : ∀ᶠ i in l,error i ≤ δ i*K := by
    filter_upwards [hsmall] with i hi
    exact ((hcontrol (κ i) (hκm i) (δ i) (hδ i) hi (hclose i)).2
      (U i) (G i) (hU i) (htrace i)).2.2
  have hδK := hδ0.mul_const K
  simp only [zero_mul] at hδK
  have herror : Tendsto error l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall hnon) hbound hδK
  exact WeightedCalderon.tendstoInMeasure_of_integral_bregman_error
    (domainMeasure D.carrier) p c N0 hu.1 hc hN0 γ g G l
    hγfloor hgBound hi herror

end WeightedCalderon.WeakProblem
end
