module

public import SingularGreenCorrectionSmooth
public import SingularLocalGreenTesting

/-! Actual integrated comparison of the global singular and local uniform
Green kernels with the constructed smooth annular correction. The actual
global source reading satisfies the original PDE, and true source-operator
reciprocity transfers the compact annular forcing to its actual inverse.
Every pairing is proved integrable; no Green comparison or inverse-action
certificate is supplied. Fixed local geometric/band data remain explicit.
New proof: Codex AI. Includes dimension two. -/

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

include hB hU hQ hχone htrans hUW hQW hUQ in
 theorem actualSingularGreenKernel_parametrix_pairing
    (hQB : Q ⊆ B) (q : Space (m+1)) (hq : q ∈ Q) (F : SmoothTest W)
    (hFsupp : tsupport (F : Space (m+1) → ℝ) ⊆ Q) :
    Integrable (fun x => globalGreen (q,x) * F x) (domainMeasure D.carrier) ∧
    Integrable (fun x => localGreen (q,x) * F x) (domainMeasure D.carrier) ∧
    Integrable (fun x => greenCutoffCorrection p γ a χ globalGreen localGreen transition x q * F x)
      (domainMeasure D.carrier) ∧
    (∫ x, globalGreen (q,x) * F x ∂domainMeasure D.carrier) =
      (∫ x, localGreen (q,x) * F x ∂domainMeasure D.carrier) -
      ∫ x, greenCutoffCorrection p γ a χ globalGreen localGreen transition x q * F x ∂domainMeasure D.carrier := by
  let E := annularSource q hq
  let u := reading (embed F)
  let v := reading (embed E)
  have hraw := actualSingularGreenKernel_local_parametrix_testing D hp hp2 γ a hγ haCont R hR hRreg haR
    W hWR c C δ N hc hC hδ hN hlo hhi halo hahi q (hQW hq) χ F (hχone q (hQB hq))
    (fun x hx => hχone x (hQB (hFsupp (subset_tsupport _ hx)))) B U hB hU hχone htrans hUW
    (fun x hx => hUQ.ne_of_mem hx hq)
  have herror (x : Space (m+1)) :
      linearizedCutoffRemainder p γ a χ (fun z => localGreen (q,z)) x = E x :=
    (uniformGreenAnnularSource_apply_row W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi
      χ B U Q hB hU hQ hχone htrans hUW hQW hUQ q hq x).symm
  simp_rw [herror] at hraw
  have hrecip := actualSingularSmoothReading_integral_reciprocity D hp hp2 γ a hγ haCont R hR hRreg haR (embed F) (embed E)
  change Integrable (fun x => u x * E x) (domainMeasure D.carrier) ∧
    Integrable (fun x => F x * v x) (domainMeasure D.carrier) ∧
    (∫ x, u x * E x ∂domainMeasure D.carrier) = ∫ x, F x * v x ∂domainMeasure D.carrier at hrecip
  have hEconvert := LinearizedLocal.integral_domain_eq_window (D.carrier : Set (Space (m+1))) W W.isOpen.measurableSet hWΩ
    (fun x => u x * E x) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (E.tsupport_subset hs)),mul_zero])
  have hFconvert := LinearizedLocal.integral_domain_eq_window (D.carrier : Set (Space (m+1))) W W.isOpen.measurableSet hWΩ
    (fun x => localGreen (q,x) * F x) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (F.tsupport_subset hs)),mul_zero])
  have hILW := (uniformGreenKernel_smooth_source_representation W hWb p c C δ N hp hc hC hδ hN γ a
    hγW haW hlo hhi halo hahi q (hQW hq) F).1
  have hIL : Integrable (fun x => localGreen (q,x) * F x) (domainMeasure D.carrier) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right (f := fun x => localGreen (q,x)) (g := (F : Space (m+1) → ℝ))).trans
        ((subset_tsupport _).trans F.tsupport_subset))).mp
    simpa only [IntegrableOn,domainMeasure,SobolevSpace.domainMeasure,Measure.restrict_restrict W.isOpen.measurableSet,
      inter_eq_left.mpr hWΩ] using hILW
  have heq : (fun x => F x * v x) =ᵐ[domainMeasure D.carrier]
      (fun x => greenCutoffCorrection p γ a χ globalGreen localGreen transition x q * F x) := by
    apply Eventually.of_forall
    intro x
    change F x * v x = greenCutoffCorrection p γ a χ globalGreen localGreen transition x q * F x
    by_cases hx : x ∈ Q
    · have h := actualSingularGreenCorrection_eq_source_reading D hp hp2 γ a hγ haCont R hR hRreg haR
        W hWR c C δ N hc hC hδ hN hlo hhi halo hahi χ B U Q hB hU hQ hχone htrans hUW hQW hUQ x q hx hq
      change greenCutoffCorrection p γ a χ globalGreen localGreen transition x q = v x at h
      rw [h]
      ring
    · have hz : F x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hFsupp hs))
      rw [hz,zero_mul,mul_zero]
  change (∫ x, u x * E x ∂domainMeasure D.carrier) = ∫ x, u x * E x ∂domainMeasure W at hEconvert
  change (∫ x, localGreen (q,x) * F x ∂domainMeasure D.carrier) =
    ∫ x, localGreen (q,x) * F x ∂domainMeasure W at hFconvert
  have hidentity := hraw.2.2
  change (∫ x, globalGreen (q,x) * F x ∂domainMeasure D.carrier) =
    (∫ x, localGreen (q,x) * F x ∂domainMeasure W) - ∫ x, u x * E x ∂domainMeasure W at hidentity
  rw [← hFconvert,← hEconvert,hrecip.2.2,integral_congr_ae heq] at hidentity
  exact ⟨hraw.1,hIL,hrecip.2.1.congr heq,hidentity⟩

end WeightedCalderon.SingularSource
end
