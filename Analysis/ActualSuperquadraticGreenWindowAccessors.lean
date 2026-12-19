module
public import ActualSuperquadraticGreenWindowData
/-! Exact accessors of the CONSTRUCTED compact source window.
All parameters are explicitly bound, preserving the literal actual M/L/G source.
Codex AI; attributed genuine coupled source and
native Green construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior.SuperquadraticCompactGreenWindow
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.PhysicalExterior WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def source
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    {D Dhat : SmoothBoundedDomain (m+1)} {O : Opens (Space (m+1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    {hp : 2<p} {γ : Space (m+1)→ℝ} {a : Space (m+1)→Space (m+1)}
    {hγ : SmoothPositiveWeight D.carrier γ}
    {ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))}
    {bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1)))}
    {hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)}
    {hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1)))}
    {T : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)} {K : Set (Space (m+1))}
    (w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) :
    DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1)))→L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))) :=
  exteriorEnlargedH10Source Dhat O hΓO bE hB
    (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule
    (actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O
      (frontier (Dhat.carrier : Set (Space (m+1))))) w.gluing w.exterior

def kernel
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    {D Dhat : SmoothBoundedDomain (m+1)} {O : Opens (Space (m+1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    {hp : 2<p} {γ : Space (m+1)→ℝ} {a : Space (m+1)→Space (m+1)}
    {hγ : SmoothPositiveWeight D.carrier γ}
    {ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))}
    {bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1)))}
    {hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)}
    {hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1)))}
    {T : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)} {K : Set (Space (m+1))}
    (w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) :
    Space (m+1)×Space (m+1)→ℝ :=
  actualMatchedKernelFunction Dhat (CalderonN.divergenceCoeff w.model)
    (smoothMetric_divergenceCoeff_global w.model w.smoothModel)
    w.nativeElliptic w.nativeWindow.residual

def room
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    {D Dhat : SmoothBoundedDomain (m+1)} {O : Opens (Space (m+1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    {hp : 2<p} {γ : Space (m+1)→ℝ} {a : Space (m+1)→Space (m+1)}
    {hγ : SmoothPositiveWeight D.carrier γ}
    {ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))}
    {bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1)))}
    {hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)}
    {hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1)))}
    {T : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)} {K : Set (Space (m+1))}
    (w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) :
    Opens (Space (m+1)) := w.nativeWindow.room

end WeightedCalderon.PhysicalExterior.SuperquadraticCompactGreenWindow
