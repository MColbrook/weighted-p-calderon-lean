module
public import ActualBoundaryC2NativeDatum
public import LocalNonlinearDNEnergyVariation
import Mathlib.Tactic
/-! Actual full boundary C2,alpha open-neighbourhood equality of the
dual-valued nonlinear DN responses gives the TRUE native affine-line equality,
then the actual two-sided energy/Q conclusions in both p ranges. Every
smooth real boundary direction is covered by the proved compact ambient lift.
This uses the genuine fixed smooth trace-atlas Hölder norm; equivalence of
these norms across atlas choices is established separately, not assumed here.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set Filter MeasureTheory SobolevSpace
open WeightedCalderon.CriticalRegularity
open scoped ContDiff ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

theorem actual_C2_DN_germ_affine_line
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (γ1 γ2 : X → ℝ) (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2) {a : ℝ≥0}
    (f h : ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a)
    (U : Set (ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a))
    (hU : IsOpen U) (hf : f ∈ U)
    (hDN : ∀ v ∈ U,
      nonlinearDN D hn hp γ1 hγ1 (actualBoundaryC2NativeDatum (A := A) D he hp v)=
        nonlinearDN D hn hp γ2 hγ2 (actualBoundaryC2NativeDatum (A := A) D he hp v)) :
    ∀ᶠ t : ℝ in 𝓝 0,
      nonlinearDN D hn hp γ1 hγ1 (actualBoundaryC2NativeDatum (A := A) D he hp f+
        t • actualBoundaryC2NativeDatum (A := A) D he hp h)=
      nonlinearDN D hn hp γ2 hγ2 (actualBoundaryC2NativeDatum (A := A) D he hp f+
        t • actualBoundaryC2NativeDatum (A := A) D he hp h) := by
  filter_upwards [actualBoundaryC2Holder_eventually_affine_in_open (A := A) f h U hU hf]
    with t ht
  simpa only [actualBoundaryC2NativeDatum_affine] using hDN _ ht

theorem actual_C2_DN_germ_every_smooth_direction
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (γ1 γ2 : X → ℝ) (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2) (a : ℝ≥0) (ha : a ≤ 1)
    (f : ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a)
    (U : Set (ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a))
    (hU : IsOpen U) (hf : f ∈ U)
    (hDN : ∀ v ∈ U,
      nonlinearDN D hn hp γ1 hγ1 (actualBoundaryC2NativeDatum (A := A) D he hp v)=
        nonlinearDN D hn hp γ2 hγ2 (actualBoundaryC2NativeDatum (A := A) D he hp v)) :
    ∀ h : frontier (D.carrier : Set X) → ℝ,ActualSmoothBoundaryFunction (A := A) h →
      ∃ H : ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a,H.1=h ∧
        ∀ᶠ t : ℝ in 𝓝 0,
          nonlinearDN D hn hp γ1 hγ1 (actualBoundaryC2NativeDatum (A := A) D he hp f+
            t • actualBoundaryC2NativeDatum (A := A) D he hp H)=
          nonlinearDN D hn hp γ2 hγ2 (actualBoundaryC2NativeDatum (A := A) D he hp f+
            t • actualBoundaryC2NativeDatum (A := A) D he hp H) := by
  intro h hh
  obtain ⟨H,hH⟩ := actual_smooth_boundary_mem_actual_C2_holder (A := A) a ha h hh
  exact ⟨H,hH,actual_C2_DN_germ_affine_line D hn hp he γ1 γ2 hγ1 hγ2 f H U hU hf hDN⟩

theorem superquadraticBoundaryQ_eq_of_actual_C2_DN_germ
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 2 < p)
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    {γ1 γ2 u1 u2 : X → ℝ} {g1 g2 : X → X}
    (hγ1 : SmoothPositiveWeight D.carrier γ1) (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 g1) (hu2 : IsWeakSolution D.carrier p γ2 u2 g2)
    {a : ℝ≥0} (f h : ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a)
    (hTrace1 : geometricTrace D hu1.2.1=boundaryValue D (actualBoundaryC2NativeDatum (A := A) D he hu1.1 f))
    (hTrace2 : geometricTrace D hu2.2.1=boundaryValue D (actualBoundaryC2NativeDatum (A := A) D he hu2.1 f))
    (U : Set (ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a))
    (hU : IsOpen U) (hf : f ∈ U)
    (hDN : ∀ v ∈ U,
      nonlinearDN D hn hu1.1 γ1 hγ1 (actualBoundaryC2NativeDatum (A := A) D he hu1.1 v)=
        nonlinearDN D hn hu2.1 γ2 hγ2 (actualBoundaryC2NativeDatum (A := A) D he hu2.1 v)) :
    superquadraticBoundaryQ D hp hγ1 hu1 (actualBoundaryC2NativeDatum (A := A) D he hu1.1 h)=
      superquadraticBoundaryQ D hp hγ2 hu2 (actualBoundaryC2NativeDatum (A := A) D he hu2.1 h) := by
  apply superquadraticBoundaryQ_eq_of_eventual_affine_line_nonlinearDN_eq
    D hn hp hγ1 hγ2 hu1 hu2 _ _ hTrace1 hTrace2
  exact actual_C2_DN_germ_affine_line D hn hu1.1 he γ1 γ2 hγ1 hγ2 f h U hU hf hDN

theorem singularReducedQuadraticCost_eq_of_actual_C2_DN_germ
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p) (hp2 : p < 2)
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    {γ1 γ2 u1 u2 H : X → ℝ} {g1 g2 h : X → X}
    (hγ1 : SmoothPositiveWeight D.carrier γ1) (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 g1) (hu2 : IsWeakSolution D.carrier p γ2 u2 g2)
    (hH : MemW1p D.carrier p H h) {a : ℝ≥0}
    (f v : ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a)
    (hTrace1 : geometricTrace D hu1.2.1=boundaryValue D (actualBoundaryC2NativeDatum (A := A) D he hp f))
    (hTrace2 : geometricTrace D hu2.2.1=boundaryValue D (actualBoundaryC2NativeDatum (A := A) D he hp f))
    (hTraceH : geometricTrace D hH=boundaryValue D (actualBoundaryC2NativeDatum (A := A) D he hp v))
    (δ1 δ2 M : ℝ) (hδ1 : 0 < δ1) (hδ2 : 0 < δ2) (hM : 0 < M)
    (hBound : ∀ᵐ x ∂domainMeasure D.carrier,‖h x‖ ≤ M)
    (hWindow1 : ∀ᵐ x ∂domainMeasure D.carrier,h x=0 ∨ δ1 ≤ ‖g1 x‖)
    (hWindow2 : ∀ᵐ x ∂domainMeasure D.carrier,h x=0 ∨ δ2 ≤ ‖g2 x‖)
    (U : Set (ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a))
    (hU : IsOpen U) (hf : f ∈ U)
    (hDN : ∀ w ∈ U,
      nonlinearDN D hn hp γ1 hγ1 (actualBoundaryC2NativeDatum (A := A) D he hp w)=
        nonlinearDN D hn hp γ2 hγ2 (actualBoundaryC2NativeDatum (A := A) D he hp w)) :
    SingularRecovery.reducedQuadraticCost γ1 g1 (hH.gradient_memLp.toLp h)=
      SingularRecovery.reducedQuadraticCost γ2 g2 (hH.gradient_memLp.toLp h) := by
  apply singularReducedQuadraticCost_eq_of_eventual_affine_line_nonlinearDN_eq
    D hn hp hp2 hγ1 hγ2 hu1 hu2 hH _ _ hTrace1 hTrace2 hTraceH δ1 δ2 M
      hδ1 hδ2 hM hBound hWindow1 hWindow2
  exact actual_C2_DN_germ_affine_line D hn hp he γ1 γ2 hγ1 hγ2 f v U hU hf hDN

end WeightedCalderon.WeakProblem
