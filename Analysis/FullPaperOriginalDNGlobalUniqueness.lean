module
public import FullPaperWeakDNSourceBridge
public import OriginalDNGlobalUniqueness
/-! Pure canonical weak-operator statement of the global inverse theorem.
SameNonlinearDN quantifies EVERY true original W1p state and EVERY full W1p
test pair. Its separately checked equivalence with the entire native
fractional-trace DN map is reused, not weakened to smooth measurements.
The target statement uses only the pure mathematical vocabulary of the
new Mathlib-only statement vocabulary; no analytic certificate is a hypothesis.
Codex AI. Canonical bridge by Codex AI and earlier
Codex AI, and all original global proof attributions remain.
No Challenge is imported. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem nonlinear_DN_global_uniqueness {m : ℕ}
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 < m + 1)
    (p : ℝ) (hp : 1 < p) (hpne : p ≠ 2)
    (γ1 γ2 : Space (m + 1) → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hDN : SameNonlinearDN D.carrier p γ1 γ2) :
    EqOn γ1 γ2 (closure (D.carrier : Set (Space (m + 1)))) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (le_of_lt hp))⟩
  exact WeightedCalderon.CriticalRegularity.original_nonlinear_DN_global_uniqueness
    (toSourceDomain D) hn hp hpne γ1 γ2 hγ1 hγ2
      ((sameNonlinearDN_iff_geometric_nonlinearDN_eq
        D (by omega) hp γ1 γ2 hγ1 hγ2).mp hDN)

end PalomarPaper
