module

public import SingularClassicalSource
public import SingularGreenRepresentation
public import LocalGreenParametrixTesting

/-! Actual global singular source solutions in the local annular Green
parametrix testing identity. The classical source equation is derived
from the genuine global constrained weak inverse; it is not an input.
The local kernel is the actually constructed unshifted DJ inverse on the
same regular window. This still displays the chosen local quantitative
bands and actual cutoff geometry; their eventual local existence and
pointwise diagonal comparison are separate assembly steps.
New proof: Codex AI. Dimension two is retained. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (W : TopologicalSpace.Opens (Space (m+1))) (hWR : (W : Set (Space (m+1))) ⊆ R)
    (c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (hlo : ∀ x ∈ W, c ≤ γ x) (hhi : ∀ x ∈ W, γ x ≤ C)
    (halo : ∀ x ∈ W, δ ≤ ‖a x‖) (hahi : ∀ x ∈ W, ‖a x‖ ≤ N)
local notation "hWΩ" => hWR.trans (hRreg.trans inter_subset_left)
local notation "hWb" => D.bounded.subset hWΩ
local notation "hγW" => smoothPositiveWeight_contDiffOn_regular D γ hγ W hWΩ
local notation "haW" => haR.mono hWR
local notation "localGreen" => uniformGreenKernel (m := m) W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi
local notation "globalGreen" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "embed" => openTestInclusion (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1))) W hWR
local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR

 theorem actualSingularGreenKernel_local_parametrix_testing
    (q : Space (m+1)) (hq : q ∈ W) (χ F : SmoothTest W)
    (hχq : χ q = 1) (hχF : ∀ x ∈ Function.support (F : Space (m+1) → ℝ), χ x = 1)
    (B U : Set (Space (m+1))) (hB : IsOpen B) (hU : IsOpen U)
    (hχone : ∀ x ∈ B, χ x = 1) (htrans : tsupport (χ : Space (m+1) → ℝ) \ B ⊆ U)
    (hUW : U ⊆ (W : Set (Space (m+1)))) (hUq : ∀ x ∈ U, x ≠ q) :
    Integrable (fun x => globalGreen (q,x) * F x) (domainMeasure D.carrier) ∧
    Integrable (fun x => reading (embed F) x * linearizedCutoffRemainder p γ a χ (fun z => localGreen (q,z)) x)
      (domainMeasure W) ∧
    (∫ x, globalGreen (q,x) * F x ∂domainMeasure D.carrier) =
      (∫ x, localGreen (q,x) * F x ∂domainMeasure W) -
      ∫ x, reading (embed F) x * linearizedCutoffRemainder p γ a χ (fun z => localGreen (q,z)) x ∂domainMeasure W := by
  have hu := actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR (embed F)
  have hclass := actualSingularSmoothReading_classical_source D hp hp2 γ a hγ haCont R hR hRreg haR (embed F)
  have hPDE (x : Space (m+1)) (hx : x ∈ tsupport (χ : Space (m+1) → ℝ)) :
      -(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient (reading (embed F)) z) i) x) = F x :=
    hclass x (hWR (χ.tsupport_subset hx))
  have hlocal := uniformGreenKernel_annular_parametrix_testing W hWb p c C δ N hp hc hC hδ hN γ a
    hγW haW hlo hhi halo hahi q hq χ F hχq hχF B U hB hU hχone htrans hUW hUq
    (reading (embed F)) (hu.mono hWR) hPDE
  have hglobal := actualSingularGreenKernel_smooth_source_representation D hp hp2 γ a hγ haCont R hR hRreg haR
    q (hWR hq) (embed F)
  change Integrable (fun x => globalGreen (q,x) * F x) (domainMeasure D.carrier) ∧
    (∫ x, globalGreen (q,x) * F x ∂domainMeasure D.carrier) = reading (embed F) q at hglobal
  refine ⟨hglobal.1,hlocal.1,?_⟩
  rw [hglobal.2]
  linarith [hlocal.2]

end WeightedCalderon.SingularSource
end
