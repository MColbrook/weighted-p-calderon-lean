module

public import SuperquadraticGreenDiagonalComparison
public import SmoothLinearizedTestPairing

/-! Actual local point-source law of the global superquadratic weighted
kernel, for every compact test in a constructed inner parametrix window.
The annular correction is the genuine source reading; its forcing vanishes
on the inner window, so actual compact formal self-adjointness kills its
pairing. The genuine uniform Dirichlet pole law supplies the delta term.
All integrals are proved integrable; no Green law, pole L2 assertion,
positivity or inverse certificate is assumed. New proof: Codex AI
Codex AI; actual source readings by Codex AI.
Dimension two is retained. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "Rect" => KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha Rstar

local notation "globalGreen" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
open WeightedCalderon.GreenSource

variable (W : TopologicalSpace.Opens (Space (m+1))) (hWR : (W : Set (Space (m+1))) ⊆ boundaryJoinedRegular D.carrier a Γ)
    (δW : ℝ) (hδW : 0 < δW) (haloW : ∀ x ∈ W, δW ≤ ‖a x‖)
local notation "hWΩ" => hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
local notation "hWb" => D.bounded.subset hWΩ
local notation "hp1" => (lt_trans (show (1 : ℝ) < 2 from one_lt_two) hp)
local notation "hγW" => hγR.mono hWR
local notation "haW" => haR.mono hWR
local notation "hloW" => (fun x hx => hγlo x (hWΩ hx))
local notation "hhiW" => (fun x hx => hγhi x (hWΩ hx))
local notation "hahiW" => (fun x hx => hahi x (hWΩ hx))
local notation "localGreen" => uniformGreenKernel (m := m) W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW

variable (χ : SmoothTest W) (B U Q : Set (Space (m+1))) (hB : IsOpen B) (hU : IsOpen U) (hQ : IsOpen Q)
    (hχone : ∀ x ∈ B, χ x = 1) (htrans : tsupport (χ : Space (m+1) → ℝ) \ B ⊆ U)
    (hUW : U ⊆ (W : Set (Space (m+1)))) (hQW : Q ⊆ (W : Set (Space (m+1)))) (hUQ : Disjoint U Q)
local notation "annularSource" => uniformGreenAnnularSource W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW
  χ B U Q hB hU hQ hχone htrans hUW hQW hUQ
local notation "transition" => tsupport (χ : Space (m+1) → ℝ) \ B

local notation "Ropen" => (⟨Rstar,boundaryJoinedRegular_isOpen D a haCont Γ⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "embed" => openTestInclusion Ropen W hWR
local notation "reading" => actualBoundarySmoothReading D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "annularSupport" => uniformGreenAnnularSource_tsupport_subset W hWb p c C δW N hp1 hc hC hδW hN γ a
  hγW haW hloW hhiW haloW hahiW χ B U Q hB hU hQ hχone htrans hUW hQW hUQ

include hB hU hQ hχone htrans hUW hQW hUQ hWR hδW haloW in
 theorem actualSuperquadraticGreenKernel_point_source_on_inner_window
    (hQB : Q ⊆ B) (q : Space (m+1)) (hq : q ∈ Q)
    (φ : TestFunctionOn (m+1) Q) :
    Integrable (fun x => globalGreen (q,x) *
      (-(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) ∧
      (∫ x, globalGreen (q,x) *
        (-(∑ i : Fin (m+1), PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) = φ.1.toFun q := by
  let K := tsupport (χ : Space (m+1) → ℝ)
  have hK : IsCompact K := χ.hasCompactSupport
  have hKR : K ⊆ Rstar := χ.tsupport_subset.trans hWR
  let E := annularSource q hq
  have hEK : tsupport (E : Space (m+1) → ℝ) ⊆ K := (annularSupport q hq).trans sdiff_subset
  let u := reading K hK hKR (embed E) hEK
  have hu := actualBoundarySmoothReading_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (embed E) hEK
  have hPDE := actualBoundarySmoothReading_classical_source D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (embed E) hEK
  have hEzero (x : Space (m+1)) (hx : x ∈ Q) : E x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := (E : Space (m+1) → ℝ)) (fun hs => hUQ.ne_of_mem (htrans ((annularSupport q hq) hs)) hx rfl)
  have hneQ : ∀ x ∈ Q, a x ≠ 0 := fun x hx =>
    norm_pos_iff.mp (lt_of_lt_of_le hδW (haloW x (hQW hx)))
  let F : SmoothTest (⟨Q,hQ⟩ : TopologicalSpace.Opens (Space (m+1))) :=
    uniformTestForcing Q hQ p γ a ((hγW).mono hQW) ((haW).mono hQW) hneQ φ
  have hF (x : Space (m+1)) : F x =
      -(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x) := by
    simpa only [uniformTestFlux] using uniformTestForcing_apply Q hQ p γ a
      ((hγW).mono hQW) ((haW).mono hQW) hneQ φ x
  have hP := smooth_local_linearized_test_pairing Q hQ p γ a ((hγW).mono hQW) ((haW).mono hQW) hneQ
    u (hu.mono (hQW.trans hWR)) φ
  have hzero (x : Space (m+1)) : (-(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient u z) i) x)) * φ.1.toFun x = 0 := by
    by_cases hx : x ∈ Q
    · have h := hPDE x (hWR (hQW hx))
      change -(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient u z) i) x) = E x at h
      rw [h,hEzero x hx,zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (φ.2 hs)),mul_zero]
  have hPzero : (∫ x, u x * F x) = 0 := by
    change (∫ x, u x * uniformTestForcing Q hQ p γ a ((hγW).mono hQW) ((haW).mono hQW) hneQ φ x) = 0
    rw [hP.2.2]
    simp_rw [hzero]
    exact integral_zero _ _
  let ψ : TestFunctionOn (m+1) (W : Set (Space (m+1))) := ⟨φ.1,φ.2.trans hQW⟩
  have hlocal := uniformGreenKernel_point_source_rows W hWb p c C δW N hp1 hc hC hδW hN γ a
    hγW haW hloW hhiW haloW hahiW q (hQW hq) ψ
  have hILW : Integrable (fun x => localGreen (q,x) * F x) (domainMeasure W) := by
    simpa only [hF] using hlocal.1
  have hSupp : Function.support (fun x => localGreen (q,x) * F x) ⊆ (W : Set (Space (m+1))) :=
    (Function.support_mul_subset_right (f := fun x => localGreen (q,x)) (g := (F : Space (m+1) → ℝ))).trans
      ((subset_tsupport _).trans (F.tsupport_subset.trans hQW))
  have hIL : Integrable (fun x => localGreen (q,x) * F x) :=
    (integrableOn_iff_integrable_of_support_subset hSupp).mp hILW
  have hLvalue : (∫ x, localGreen (q,x) * F x) = φ.1.toFun q := by
    have he : (∫ x, localGreen (q,x) * F x ∂domainMeasure W) =
        ∫ x, localGreen (q,x) * F x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hQW (F.tsupport_subset hs))),mul_zero]
    rw [← he]
    simpa only [hF] using hlocal.2
  have heq : (fun x => globalGreen (q,x) * F x) =ᵐ[volume]
      (fun x => localGreen (q,x) * F x - u x * F x) := by
    have hne : ∀ᵐ x ∂(volume : Measure (Space (m+1))), x ≠ q := by simp [ae_iff]
    filter_upwards [hne] with x hne
    by_cases hx : x ∈ Q
    · have h := actualSuperquadraticGreenKernel_eq_local_sub_correction D c C N hp hc hC hN γ a
        hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        W hWR δW hδW haloW χ B U Q hB hU hQ hχone htrans hUW hQW hUQ hQB x q hx hq hne
      have hcorrEq := actualSuperquadraticGreenCorrection_eq_source_reading D c C N hp hc hC hN γ a
        hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        W hWR δW hδW haloW χ B U Q hB hU hQ hχone htrans hUW hQW hUQ K hK hKR sdiff_subset x q hx hq
      change greenCutoffCorrection p γ a χ globalGreen localGreen transition x q = u x at hcorrEq
      rw [hcorrEq] at h
      rw [actualSuperquadraticGreenKernel_symmetric D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
        hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q x,
        uniformGreenKernel_symmetric W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW q x,h]
      ring
    · have hz : F x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (F.tsupport_subset hs))
      rw [hz,mul_zero,mul_zero,mul_zero,sub_zero]
  have hPu : Integrable (fun x => u x * F x) := hP.1
  have hGI : Integrable (fun x => globalGreen (q,x) * F x) := (hIL.sub hPu).congr heq.symm
  have hvalue : (∫ x, globalGreen (q,x) * F x) = φ.1.toFun q := by
    rw [integral_congr_ae heq,integral_sub hIL hPu,hPzero,sub_zero]
    exact hLvalue
  simpa only [hF] using And.intro hGI hvalue

end WeightedCalderon.SuperquadraticSource
end
