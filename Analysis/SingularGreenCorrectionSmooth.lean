module

public import UniformGreenAnnularSources
public import SingularGreenRepresentation
public import SingularSmoothReciprocity

/-! A genuinely jointly smooth correction through the inner diagonal,
constructed as the literal compact annular integral of the actual global
singular and actual local uniform DJ kernels. It equals the actual global
constrained inverse applied to the genuine compact annular forcing, for
every pole and observation point in the fixed inner window. Smoothness is
proved from separated kernel products and compact integration, without
assuming differentiability of an L2-valued source family or a smooth inverse
certificate. Fixed-window geometric/numerical data remain displayed.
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

variable (χ : SmoothTest W) (B U Q : Set (Space (m+1))) (hB : IsOpen B) (hU : IsOpen U) (hQ : IsOpen Q)
    (hχone : ∀ x ∈ B, χ x = 1) (htrans : tsupport (χ : Space (m+1) → ℝ) \ B ⊆ U)
    (hUW : U ⊆ (W : Set (Space (m+1)))) (hQW : Q ⊆ (W : Set (Space (m+1)))) (hUQ : Disjoint U Q)
local notation "annularSource" => uniformGreenAnnularSource W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi
  χ B U Q hB hU hQ hχone htrans hUW hQW hUQ
local notation "transition" => tsupport (χ : Space (m+1) → ℝ) \ B

include hB hU hQ htrans hUW hQW hUQ in
 theorem actualSingularGreenCorrection_joint_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Space (m+1) × Space (m+1) =>
        greenCutoffCorrection p γ a χ globalGreen localGreen transition z.1 z.2) (Q ×ˢ Q) := by
  have hglob : ContDiffOn ℝ (⊤ : ℕ∞) globalGreen (Q ×ˢ U) :=
    (actualSingularGreenKernel_smooth D hp hp2 γ a hγ haCont R hR hRreg haR).mono
      (fun z hz => ⟨hWR (hQW hz.1),hWR (hUW hz.2),hUQ.symm.ne_of_mem hz.1 hz.2⟩)
  exact greenCutoffCorrection_joint_contDiffOn U Q Q transition hU hQ hQ (χ.hasCompactSupport.diff hB) htrans
    p γ a ((hγW).mono hUW) ((haW).mono hUW)
    (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x (hUW hx)))) χ χ.contDiff.contDiffOn
    globalGreen localGreen hglob
    (uniformGreenKernel_contDiffOn_separated W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi
      U Q hUW hQW hUQ)

 theorem actualSingularGreenCorrection_eq_source_reading
    (x y : Space (m+1)) (hx : x ∈ Q) (hy : y ∈ Q) :
    greenCutoffCorrection p γ a χ globalGreen localGreen transition x y = reading (embed (annularSource y hy)) x := by
  have hsupport := uniformGreenAnnularSource_tsupport_subset W hWb p c C δ N hp hc hC hδ hN γ a
    hγW haW hlo hhi halo hahi χ B U Q hB hU hQ hχone htrans hUW hQW hUQ y hy
  have hKΩ : transition ⊆ (D.carrier : Set (Space (m+1))) := htrans.trans (hUW.trans hWΩ)
  have hconvert := LinearizedLocal.integral_domain_eq_window (D.carrier : Set (Space (m+1))) transition
    (χ.hasCompactSupport.diff hB).measurableSet hKΩ (fun z => globalGreen (x,z) * annularSource y hy z)
    (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hsupport hs)),mul_zero])
  have hrep := actualSingularGreenKernel_smooth_source_representation D hp hp2 γ a hγ haCont R hR hRreg haR
    x (hWR (hQW hx)) (embed (annularSource y hy))
  change Integrable (fun z => globalGreen (x,z) * annularSource y hy z) (domainMeasure D.carrier) ∧
    (∫ z, globalGreen (x,z) * annularSource y hy z ∂domainMeasure D.carrier) =
      reading (embed (annularSource y hy)) x at hrep
  change (∫ z in transition, globalGreen (x,z) * annularSource y hy z) = _
  exact hconvert.symm.trans hrep.2

end WeightedCalderon.SingularSource
end
