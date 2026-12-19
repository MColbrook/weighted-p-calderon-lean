module
public import WeakDirichletUniqueness
public import GeometricTrace
/-! Original weak Dirichlet uniqueness with the SAME fixed datum for
BOTH states, for EVERY p>1. Genuine simultaneous weak traces are
identified through the actual fractional trace; only AE positive weight
is required. No smooth-weight or solution certificate is added. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_weak_Dirichlet_unique_of_common_trace
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    {p : ℝ} {gamma u v f : Space (m+1) → ℝ}
    {g h k : Space (m+1) → Space (m+1)}
    (hu : IsWeakSolution D.carrier p gamma u g)
    (hv : IsWeakSolution D.carrier p gamma v h)
    (hf : MemW1p D.carrier p f k)
    (huf : SameTrace D.carrier p u f g k)
    (hvf : SameTrace D.carrier p v f h k)
    (hgamma : ∀ᵐ x∂domainMeasure D.carrier,0 < gamma x) :
    u=ᵐ[domainMeasure D.carrier] v ∧ g=ᵐ[domainMeasure D.carrier] h := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hu.1.le⟩
  have hU := (geometricTrace_eq_iff_sameTrace D hu.2.1 hf).mpr huf
  have hV := (geometricTrace_eq_iff_sameTrace D hv.2.1 hf).mpr hvf
  exact weakDirichlet_unique_ae D hn hu hv
    ((geometricTrace_eq_iff_sameTrace D hu.2.1 hv.2.1).mp (hU.trans hV.symm)) hgamma

end WeightedCalderon.WeakProblem
end
