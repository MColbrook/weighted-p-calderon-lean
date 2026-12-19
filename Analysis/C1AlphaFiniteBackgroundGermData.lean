module
public import C1AlphaCompactFiniteNoncriticalBackgrounds
public import SourceC2GermOriginalFluxQuadraticValues
/-! The exact finite-background construction together with the actual data
implication in manuscript Corollary6.3, lines2677--2685. The SAME N/f/c/U are
chosen before all coefficient pairs. Full real C2,alpha open germs at EVERY f_i
supply a selected first noncritical state, fixed native flux equality and
canonical quadratic equality in EVERY smooth direction. Global inverse
continuation and the final MOREOVER equality remain a separate composition.
Codex AI; attributed actual compact first-log family,
literal C1,alpha topology, full C2,alpha native injection and energy bridges. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open WeightedCalderon.WeakProblem
open scoped ContDiff NNReal ENNReal InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_C1alpha_finite_backgrounds_with_C2_germ_flux_quadratic_data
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
        ∃ i : Fin N,
          (∀ y∈closure (D.carrier : Set (Space (m+1))),
            c≤‖gradient (U x1 i) y‖ ∧ gradient (U x1 i) y≠0) ∧
          nonlinearDN D (by omega) hp
              (smoothClosedC1AlphaWeightRepresentative x1.val)
              (smoothClosedC1AlphaWeightRepresentative_spec x1.val).1
              (originalSmoothBoundaryDatum D hp
                ((f i) : Space (m+1) → ℝ) (f i).contDiff)=
            nonlinearDN D (by omega) hp
              (smoothClosedC1AlphaWeightRepresentative x2.val)
              (smoothClosedC1AlphaWeightRepresentative_spec x2.val).1
              (originalSmoothBoundaryDatum D hp
                ((f i) : Space (m+1) → ℝ) (f i).contDiff) ∧
          ∀ (H : Space (m+1) → ℝ) (hH : ContDiff ℝ ∞ H),
            nonlinearBoundaryQuadraticValue D (by omega) hp
                (smoothClosedC1AlphaWeightRepresentative x1.val)
                (smoothClosedC1AlphaWeightRepresentative_spec x1.val).1
                (originalSmoothBoundaryDatum D hp
                  ((f i) : Space (m+1) → ℝ) (f i).contDiff)
                (originalSmoothBoundaryDatum D hp H hH)=
              nonlinearBoundaryQuadraticValue D (by omega) hp
                (smoothClosedC1AlphaWeightRepresentative x2.val)
                (smoothClosedC1AlphaWeightRepresentative_spec x2.val).1
                (originalSmoothBoundaryDatum D hp
                  ((f i) : Space (m+1) → ℝ) (f i).contDiff)
                (originalSmoothBoundaryDatum D hp H hH) := by
  obtain ⟨N,f,c,U,hN,hc,hStates,hMargin⟩ :=
    exists_actual_finite_noncritical_backgrounds_for_C1alpha_compact_smooth_weights
      D hn p hp hp2 α hα hα1 K hK hKne
  refine ⟨N,f,c,U,hN,hc,hStates,hMargin,?_⟩
  intro x1 x2 hGerms
  obtain ⟨i,hi⟩ := hMargin x1
  obtain ⟨V,hV,hfi,hDN⟩ := hGerms i
  obtain ⟨hBase,hQuadratic⟩ :=
    source_C2_DN_germ_original_flux_and_quadratic_values D (by omega) hp
      (smoothClosedC1AlphaWeightRepresentative x1.val)
      (smoothClosedC1AlphaWeightRepresentative x2.val)
      (smoothClosedC1AlphaWeightRepresentative_spec x1.val).1
      (smoothClosedC1AlphaWeightRepresentative_spec x2.val).1
      (α : ℝ) (by exact_mod_cast hα) (by exact_mod_cast hα1)
      ((f i) : Space (m+1) → ℝ) (f i).contDiff V hV hfi hDN
  exact ⟨i,hi,hBase,hQuadratic⟩

end WeightedCalderon.CriticalRegularity
