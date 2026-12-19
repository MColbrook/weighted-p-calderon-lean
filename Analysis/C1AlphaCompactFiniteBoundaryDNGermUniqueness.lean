module
public import C1AlphaFiniteBackgroundGermData
public import SmoothClosedC1AlphaWeightExt
public import OriginalFluxQuadraticGlobalUniqueness
/-! The COMPLETE original manuscript Corollary6.3 in the actual topologies:
a nonempty smooth positive coefficient class compact in the LITERAL closed
C1,alpha norm gives N>=1 fixed real smooth boundary values and a common positive
gradient margin on the ENTIRE closure. The SAME original weak solutions,
original-p trace and EVERY-solution identification are retained.

MOREOVER equality of the genuine full real C2,alpha boundary-DN germs at
EVERY one of those fixed data, with equality in the ENTIRE actual fractional
trace dual, implies equality of the actual coefficient points. Only the
first chosen background is noncritical; the second background, its collar
and both source/Green continuation problems are constructed by the source
uniqueness theorem. No higher coefficient compactness, second-background,
PDE, kernel, variation or global-DN-map certificate is supplied.
Both strict p regimes, p=n, n>=3 and the SAME fixed alpha in (0,1) are kept.

Codex AI; attributed first-log uniform-family and
uncapping/compactness, actual C1,alpha/C2,alpha norms/atlas equivalence/native
trace injection, true energy variation and original global flux/Q uniqueness
proofs reused. New assembly is awaiting separate scoped AI review; this source
does not itself assert production/Comparator or human acceptance. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open WeightedCalderon.WeakProblem
open scoped ContDiff NNReal ENNReal InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_finite_noncritical_backgrounds_and_full_C2_DN_germ_uniqueness
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1)
    (p : ℝ) (hp : 1<p) (hp2 : p≠2) [Fact (1 ≤ ENNReal.ofReal p)]
    (α : ℝ≥0) (hα : 0<α) (hα1 : α<1)
    (K : Set (SmoothClosedC1AlphaWeight D α)) (hK : IsCompact K)
    (hKne : K.Nonempty) :
    ∃ (N : ℕ)
      (f : Fin N → SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
      (c : ℝ) (U : K → Fin N → Space (m+1) → ℝ),
      1 ≤ N ∧ 0<c ∧
      (∀ x i,ContDiff ℝ 1 (U x i) ∧
        IsWeakSolution D.carrier p (smoothClosedC1AlphaWeightRepresentative x.val)
          (U x i) (gradient (U x i)) ∧
        SameTrace D.carrier p (U x i) ((f i) : Space (m+1) → ℝ)
          (gradient (U x i)) (gradient ((f i) : Space (m+1) → ℝ)) ∧
        EqOn (U x i) ((f i) : Space (m+1) → ℝ)
          (frontier (D.carrier : Set (Space (m+1)))) ∧
        ∀ (u : Space (m+1) → ℝ) (g : Space (m+1) → Space (m+1)),
          IsWeakSolution D.carrier p
            (smoothClosedC1AlphaWeightRepresentative x.val) u g →
          SameTrace D.carrier p u ((f i) : Space (m+1) → ℝ) g
            (gradient ((f i) : Space (m+1) → ℝ)) →
          U x i=ᵐ[domainMeasure D.carrier]u ∧
          gradient (U x i)=ᵐ[domainMeasure D.carrier]g) ∧
      (∀ x,∃ i : Fin N,∀ y∈closure (D.carrier : Set (Space (m+1))),
        c≤‖gradient (U x i) y‖ ∧ gradient (U x i) y≠0) ∧
      ∀ x1 x2 : K,
        (∀ i : Fin N,∃ V : Set (SourceBoundaryC2Holder D (α : ℝ)),
          IsOpen V ∧
          sourceBoundaryC2OfSmoothAmbient D (α : ℝ)
            (by exact_mod_cast hα) (by exact_mod_cast hα1)
            ((f i) : Space (m+1) → ℝ) (f i).contDiff∈V ∧
          ∀ v∈V,
            nonlinearDN D (by omega) hp
              (smoothClosedC1AlphaWeightRepresentative x1.val)
              (smoothClosedC1AlphaWeightRepresentative_spec x1.val).1
              (sourceBoundaryC2NativeDatum D hp (α : ℝ) v)=
            nonlinearDN D (by omega) hp
              (smoothClosedC1AlphaWeightRepresentative x2.val)
              (smoothClosedC1AlphaWeightRepresentative_spec x2.val).1
              (sourceBoundaryC2NativeDatum D hp (α : ℝ) v)) →
        x1.val=x2.val := by
  obtain ⟨N,f,c,U,hN,hc,hStates,hMargin,hData⟩ :=
    exists_actual_C1alpha_finite_backgrounds_with_C2_germ_flux_quadratic_data
      D hn p hp hp2 α hα hα1 K hK hKne
  refine ⟨N,f,c,U,hN,hc,hStates,hMargin,?_⟩
  intro x1 x2 hGerms
  obtain ⟨i,hi,hBase,hQuadratic⟩ := hData x1 x2 hGerms
  have hs := hStates x1 i
  have hGradient : ContinuousOn (gradient (U x1 i))
      (closure (D.carrier : Set (Space (m+1)))) :=
    (actual_gradient_continuous_of_C1 (U x1 i) hs.1).continuousOn
  have hEq : EqOn (smoothClosedC1AlphaWeightRepresentative x1.val)
      (smoothClosedC1AlphaWeightRepresentative x2.val)
      (closure (D.carrier : Set (Space (m+1)))) :=
    original_flux_quadratic_global_uniqueness
      D (by omega) hp hp2
      (smoothClosedC1AlphaWeightRepresentative x1.val)
      (smoothClosedC1AlphaWeightRepresentative x2.val)
      (smoothClosedC1AlphaWeightRepresentative_spec x1.val).1
      (smoothClosedC1AlphaWeightRepresentative_spec x2.val).1
      ((f i) : Space (m+1) → ℝ) (f i).contDiff
      (U x1 i) (gradient (U x1 i)) hs.2.1 hs.2.2.1
      hGradient (fun y hy => (hi y hy).2)
      hBase (fun phi => hQuadratic phi.toFun phi.contDiff)
  exact smoothClosedC1AlphaWeight_eq_of_representative_eqOn_domain
    D α x1.val x2.val (hEq.mono subset_closure)

end WeightedCalderon.CriticalRegularity
