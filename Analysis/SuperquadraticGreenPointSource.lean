module

public import SuperquadraticPoleNeighborhood
public import SuperquadraticGreenIntegrability
public import SuperquadraticGreenHomogeneous
public import LocalPoleLawPropagation

/-! Both genuine global compact-test point-source laws of the actual
superquadratic weighted Green kernel. Constructed local annular pole laws,
proved off-pole homogeneity and actual through-pole local L1 discharge
every premise of the true cutoff propagation theorem. Physical-domain
Lebesgue pairings are derived from actual compact forcing supports.
No point-source/Green or positivity certificate is supplied.
New assembly: Codex AI; actual cutoff propagation
by Codex AI. Includes dimension two and all original components. -/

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

 theorem actualSuperquadraticGreenKernel_point_source_rows_global
    (q : Space (m+1)) (hq : q ∈ Rstar) (φ : TestFunctionOn (m+1) Rstar) :
    Integrable (fun x => globalGreen (q,x) *
      (-(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) ∧
      (∫ x, globalGreen (q,x) *
        (-(∑ i : Fin (m+1), PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) = φ.1.toFun q := by
  have hR : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
  have hneR : ∀ x ∈ Rstar, a x ≠ 0 := fun x hx =>
    ((boundaryJoinedRegular_subset_regular D.carrier a Γ) hx).2
  obtain ⟨Q,hQ,hqQ,hQR,hlocal⟩ := actualSuperquadraticGreenKernel_exists_pole_neighborhood D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => globalGreen (q,x)) (Rstar \ {q}) :=
    (actualSuperquadraticGreenKernel_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => ⟨hq,hx.1,(by simpa only [mem_singleton_iff] using hx.2 : x ≠ q).symm⟩)
  have hPDE : ∀ x ∈ Rstar \ {q}, -(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => globalGreen (q,w)) z) i) x) = 0 := by
    intro x hx
    have he := actualSuperquadraticGreenKernel_column_PDE D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q x hq hx.1
      (by simpa only [mem_singleton_iff] using hx.2 : x ≠ q).symm
    rw [he,neg_zero]
  apply local_pole_law_implies_global_compact_tests Rstar Q hR hQ hQR q hqQ p γ a hγR haR hneR
    (fun x => globalGreen (q,x))
    (actualSuperquadraticGreenKernel_locallyIntegrable_rows D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq) hgs hPDE _ φ
  intro ψ
  have h := (hlocal (smoothTestAsSupported Q hQ ψ)).2
  have hψ : (smoothTestAsSupported Q hQ ψ).1.toFun = (ψ : Space (m+1) → ℝ) := rfl
  rw [hψ] at h
  have hf (x : Space (m+1)) : smoothLinearizedForcing Q hQ p γ a
      (hγR.mono hQR) (haR.mono hQR) (fun x hx => hneR x (hQR hx)) ψ x =
      -(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient (ψ : Space (m+1) → ℝ) z) i) x) :=
    smoothLinearizedForcing_apply Q hQ p γ a (hγR.mono hQR) (haR.mono hQR) (fun x hx => hneR x (hQR hx)) ψ x
  simpa only [hf] using h

 theorem actualSuperquadraticGreenKernel_point_source_rows
    (q : Space (m+1)) (hq : q ∈ Rstar) (φ : TestFunctionOn (m+1) Rstar) :
    Integrable (fun x => globalGreen (q,x) *
      (-(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) (domainMeasure D.carrier) ∧
      (∫ x, globalGreen (q,x) *
        (-(∑ i : Fin (m+1), PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x)) ∂domainMeasure D.carrier) = φ.1.toFun q := by
  have h := actualSuperquadraticGreenKernel_point_source_rows_global D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq φ
  have hR : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
  have hRΩ : Rstar ⊆ (D.carrier : Set (Space (m+1))) :=
    (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
  have hneR : ∀ x ∈ Rstar, a x ≠ 0 := fun x hx =>
    ((boundaryJoinedRegular_subset_regular D.carrier a Γ) hx).2
  let F := uniformTestForcing Rstar hR p γ a hγR haR hneR φ
  have hf (x : Space (m+1)) : F x = -(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x) := by
    simpa only [uniformTestFlux] using uniformTestForcing_apply Rstar hR p γ a hγR haR hneR φ x
  refine ⟨h.1.restrict,?_⟩
  have he : (∫ x, globalGreen (q,x) * F x ∂domainMeasure D.carrier) =
      ∫ x, globalGreen (q,x) * F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := (F : Space (m+1) → ℝ)) (fun hs => hx (hRΩ (F.tsupport_subset hs))),mul_zero]
  simpa only [hf] using he.trans (show (∫ x, globalGreen (q,x) * F x) = φ.1.toFun q by simpa only [hf] using h.2)

 theorem actualSuperquadraticGreenKernel_point_source_columns
    (q : Space (m+1)) (hq : q ∈ Rstar) (φ : TestFunctionOn (m+1) Rstar) :
    Integrable (fun x => globalGreen (x,q) *
      (-(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) (domainMeasure D.carrier) ∧
      (∫ x, globalGreen (x,q) *
        (-(∑ i : Fin (m+1), PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x)) ∂domainMeasure D.carrier) = φ.1.toFun q := by
  have h := actualSuperquadraticGreenKernel_point_source_rows D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq φ
  have he (x : Space (m+1)) : globalGreen (x,q) = globalGreen (q,x) :=
    actualSuperquadraticGreenKernel_symmetric D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR x q
  simpa only [he] using h

end WeightedCalderon.SuperquadraticSource
end
